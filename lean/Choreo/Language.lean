/-!
# A minimal higher-order choreographic language: definitions

This file defines the language of Chapter 5: choreographies and their semantics, networks and
their semantics, endpoint projection, and typing. `Theorems.lean` states the results.

Variables are de Bruijn indices: `var 0` is the most recently bound variable.
-/

abbrev Role  := String
abbrev Roles := List Role

/-- `ρ` without `r`. -/
def Roles.without (ρ : Roles) (r : Role) : Roles := ρ.filter (· ≠ r)

/-! ## Choreographies -/

mutual
/-- Values. Local data are integers. Functions are recursive: `fn B` is `fun f x. B`, and in `B`
the argument `x` is `var 0` and the function `f` itself is `var 1`. -/
inductive Val
  | var (x : Nat)
  | lit (n : Int)
  | fn (B : Chor)

/-- Actions. -/
inductive Act
  | op (p : Role) (f : Int → Int → Int) (u₁ u₂ : Val)            -- `p` computes `f(u₁, u₂)`
  | com (p : Role) (u : Val) (q : Role)                          -- `p` sends `u` to `q`
  | cond (p : Role) (u : Val) (Q : Roles) (C₁ C₂ : Chor)         -- `p` sends its guard `u` to `Q`
  | app (ρ : Roles) (u : Val) (σ : Roles) (u' : Val)             -- `ρ` calls `u` on `u'`, held by `σ`

/-- Choreographies. -/
inductive Chor
  | ret (ρ : Roles) (u : Val)                                    -- return `u`, held by `ρ`
  | bind (A : Act) (C : Chor)                                    -- run `A`, then `C` (`var 0` is the result)
  | rt (S : Roles) (K D : Chor)                                  -- a call that `S` has yet to enter: see `Step`
end

/-- The roles that take part in an action. -/
def Act.roles : Act → Roles
  | op p ..       => [p]
  | com p _ q     => [p, q]
  | cond p _ Q .. => p :: Q
  | app ρ ..      => ρ

/-! ## Substitution

Renaming and substitution are the same traversal. A `Kit` says how to read what a map `s` assigns
to a variable (`val`) and how to extend the map under a binder (`up`). -/

structure Kit (V α : Type) where
  val : α → V
  up  : (Nat → α) → (Nat → α)

/-- `a .: s` maps variable `0` to `a` and variable `x + 1` to `s x`. -/
def cons {α : Type} (a : α) (s : Nat → α) : Nat → α
  | 0     => a
  | x + 1 => s x

infixr:70 " .: " => cons

mutual
def Val.trav {α} (k : Kit Val α) (s : Nat → α) : Val → Val
  | .var x => k.val (s x)
  | .lit n => .lit n
  | .fn B  => .fn (B.trav k (k.up (k.up s)))

def Act.trav {α} (k : Kit Val α) (s : Nat → α) : Act → Act
  | .op p f u₁ u₂     => .op p f (u₁.trav k s) (u₂.trav k s)
  | .com p u q        => .com p (u.trav k s) q
  | .cond p u Q C₁ C₂ => .cond p (u.trav k s) Q (C₁.trav k s) (C₂.trav k s)
  | .app ρ u σ u'     => .app ρ (u.trav k s) σ (u'.trav k s)

def Chor.trav {α} (k : Kit Val α) (s : Nat → α) : Chor → Chor
  | .ret ρ u  => .ret ρ (u.trav k s)
  | .bind A C => .bind (A.trav k s) (C.trav k (k.up s))
  | .rt S K D => .rt S (K.trav k s) (D.trav k s)
end

def Val.renKit : Kit Val Nat := ⟨.var, fun s => 0 .: (.succ ∘ s)⟩
def Val.subKit : Kit Val Val := ⟨id, fun s => .var 0 .: (Val.trav renKit .succ ∘ s)⟩

/-- `C.sub (u .: .var)` is `C[u/x]`, where `x` is variable `0`. -/
abbrev Chor.sub (s : Nat → Val) : Chor → Chor := Chor.trav Val.subKit s

/-- Derived bind: run `C₁`, then `C₂` with the result of `C₁` as `var 0`. -/
def Chor.andThen : Chor → Chor → Chor
  | ret _ u,  C₂ => C₂.sub (u .: .var)
  | bind A C, C₂ => bind A (C.andThen (C₂.trav Val.renKit (Val.renKit.up .succ)))
  | rt S K D, C₂ => rt S (K.andThen C₂) (D.andThen C₂)

/-- The runtime term, or only `D` if every role has entered. -/
def Chor.pending : Roles → Chor → Chor → Chor
  | [], _, D => D
  | S,  K, D => rt S K D

/-! ## Semantics of choreographies -/

inductive Label
  | tau (p : Role)                             -- `p` computes or enters a call
  | com (p : Role) (n : Int) (q : Role)        -- `p` sends `n` to `q`
  | cast (p : Role) (n : Int) (Q : Roles)      -- `p` sends the guard `n` to `Q`

def Label.roles : Label → Roles
  | tau p      => [p]
  | com p _ q  => [p, q]
  | cast p _ Q => p :: Q

inductive Step : Chor → Label → Chor → Prop
  | op :
      Step (.bind (.op p f (.lit m) (.lit n)) C) (.tau p) (C.sub (.lit (f m n) .: .var))
  | com :
      Step (.bind (.com p (.lit n) q) C) (.com p n q) (C.sub (.lit n .: .var))
  | cond :
      Step (.bind (.cond p (.lit n) Q C₁ C₂) C) (.cast p n Q) ((if n ≠ 0 then C₁ else C₂).andThen C)
  /-- The first role enters a call `K`. In `rt S K D`, the roles in `S` have yet to enter `K`, and `D`
  is the current state of the unfolded call, followed by the rest of the choreography. -/
  | call : r ∈ ρ → K = .bind (.app ρ (.fn B) σ u) C →
      Step K (.tau r) (.pending (Roles.without ρ r) K ((B.sub (u .: .fn B .: .var)).andThen C))
  /-- Another role enters. -/
  | enter : r ∈ S →
      Step (.rt S K D) (.tau r) (.pending (S.without r) K D)
  /-- Roles that have entered can proceed. -/
  | inside : Step D l D' → (∀ r ∈ l.roles, r ∉ S) →
      Step (.rt S K D) l (.rt S K D')
  /-- Out-of-order execution. -/
  | delay : Step C l C' → (∀ r ∈ l.roles, r ∉ A.roles) →
      Step (.bind A C) l (.bind A C')

/-! ## Networks

A network runs one program per role. Its syntax, substitution and derived bind mirror those of
choreographies. The extra value `bot` stands for an argument or a result that the role does not hold. -/

mutual
inductive LVal
  | var (x : Nat)
  | lit (n : Int)
  | fn (P : Proc)
  | bot

inductive Pre
  | op (f : Int → Int → Int) (w₁ w₂ : LVal)
  | send (q : Role) (w : LVal)
  | recv (p : Role)
  | cast (Q : Roles) (w : LVal) (P₁ P₂ : Proc)     -- send the guard `w` to `Q` and branch on it
  | branch (p : Role) (P₁ P₂ : Proc)               -- receive a guard from `p` and branch on it
  | call (w w' : LVal)

inductive Proc
  | ret (w : LVal)
  | bind (π : Pre) (P : Proc)
end

mutual
def LVal.trav {α} (k : Kit LVal α) (s : Nat → α) : LVal → LVal
  | .var x => k.val (s x)
  | .lit n => .lit n
  | .fn P  => .fn (P.trav k (k.up (k.up s)))
  | .bot   => .bot

def Pre.trav {α} (k : Kit LVal α) (s : Nat → α) : Pre → Pre
  | .op f w₁ w₂     => .op f (w₁.trav k s) (w₂.trav k s)
  | .send q w       => .send q (w.trav k s)
  | .recv p         => .recv p
  | .cast Q w P₁ P₂ => .cast Q (w.trav k s) (P₁.trav k s) (P₂.trav k s)
  | .branch p P₁ P₂ => .branch p (P₁.trav k s) (P₂.trav k s)
  | .call w w'      => .call (w.trav k s) (w'.trav k s)

def Proc.trav {α} (k : Kit LVal α) (s : Nat → α) : Proc → Proc
  | .ret w    => .ret (w.trav k s)
  | .bind π P => .bind (π.trav k s) (P.trav k (k.up s))
end

def LVal.renKit : Kit LVal Nat  := ⟨.var, fun s => 0 .: (.succ ∘ s)⟩
def LVal.subKit : Kit LVal LVal := ⟨id, fun s => .var 0 .: (LVal.trav renKit .succ ∘ s)⟩

abbrev Proc.sub (s : Nat → LVal) : Proc → Proc := Proc.trav LVal.subKit s

def Proc.andThen : Proc → Proc → Proc
  | ret w,    P₂ => P₂.sub (w .: .var)
  | bind π P, P₂ => bind π (P.andThen (P₂.trav LVal.renKit (LVal.renKit.up .succ)))

/-- `Local r P l P'`: role `r`, running `P`, can take its part in `l` and continue as `P'`. -/
inductive Local (r : Role) : Proc → Label → Proc → Prop
  | op :
      Local r (.bind (.op f (.lit m) (.lit n)) P) (.tau r) (P.sub (.lit (f m n) .: .var))
  | call :
      Local r (.bind (.call (.fn P') w) P) (.tau r) ((P'.sub (w .: .fn P' .: .var)).andThen P)
  | send : q ≠ r →
      Local r (.bind (.send q (.lit n)) P) (.com r n q) (P.sub (.bot .: .var))
  | recv : p ≠ r →
      Local r (.bind (.recv p) P) (.com p n r) (P.sub (.lit n .: .var))
  | cast :
      Local r (.bind (.cast Q (.lit n) P₁ P₂) P) (.cast r n Q) ((if n ≠ 0 then P₁ else P₂).andThen P)
  | branch : p ≠ r →
      Local r (.bind (.branch p P₁ P₂) P) (.cast p n Q) ((if n ≠ 0 then P₁ else P₂).andThen P)

abbrev Net := Role → Proc

/-- A network steps when every role of the label takes its part, and the others do nothing. -/
def Net.Step (N : Net) (l : Label) (N' : Net) : Prop :=
  ∀ r, if r ∈ l.roles then Local r (N r) l (N' r) else N' r = N r

/-- Zero or more steps. -/
inductive Net.Steps (N : Net) : Net → Prop
  | refl : Steps N N
  | tail : Steps N N' → N'.Step l N'' → Steps N N''

/-- Every role has returned. -/
def Net.Done (N : Net) : Prop := ∀ r, ∃ w, N r = .ret w

/-! ## Endpoint projection -/

mutual
def Val.proj (r : Role) : Val → LVal
  | .var x => .var x
  | .lit n => .lit n
  | .fn B  => .fn (B.proj r)

/-- `none` if `r` does not take part in the action. -/
def Act.proj (r : Role) : Act → Option Pre
  | .op p f u₁ u₂     => if r = p then some (.op f (u₁.proj r) (u₂.proj r)) else none
  | .com p u q        => if r = p then some (.send q (u.proj r))
                         else if r = q then some (.recv p) else none
  | .cond p u Q C₁ C₂ => if r = p then some (.cast Q (u.proj r) (C₁.proj r) (C₂.proj r))
                         else if r ∈ Q then some (.branch p (C₁.proj r) (C₂.proj r)) else none
  | .app ρ u σ u'     => if r ∈ ρ then some (.call (u.proj r) (if r ∈ σ then u'.proj r else .bot))
                         else none

def Chor.proj (r : Role) : Chor → Proc
  | .ret ρ u  => .ret (if r ∈ ρ then u.proj r else .bot)
  | .bind A C => match A.proj r with
                 | some π => .bind π (C.proj r)
                 | none   => (C.proj r).sub (.bot .: .var)
  | .rt S K D => if r ∈ S then K.proj r else D.proj r
end

/-- The network that a choreography projects to. -/
def Chor.net (C : Chor) : Net := fun r => C.proj r

/-! ## Typing -/

/-- Data held by `p`, or a function run by `ρ`. -/
inductive Ty
  | data (p : Role)
  | fn (T₁ : Ty) (ρ : Roles) (T₂ : Ty)

/-- The roles that hold a value of the type. -/
def Ty.loc : Ty → Roles
  | data p   => [p]
  | fn _ ρ _ => ρ

mutual
/-- `Γ ⊢ u : T` -/
inductive ValTy : List Ty → Val → Ty → Prop
  | var : Γ[x]? = some T → ValTy Γ (.var x) T
  | lit : ValTy Γ (.lit n) (.data p)
  | fn  : ChorTy (T₁ :: .fn T₁ ρ T₂ :: Γ) ρ B T₂ → ValTy Γ (.fn B) (.fn T₁ ρ T₂)

/-- `Γ ⊢ A : T` -/
inductive ActTy : List Ty → Act → Ty → Prop
  | op   : ValTy Γ u₁ (.data p) → ValTy Γ u₂ (.data p) → ActTy Γ (.op p f u₁ u₂) (.data p)
  | com  : p ≠ q → ValTy Γ u (.data p) → ActTy Γ (.com p u q) (.data q)
  | cond : ValTy Γ u (.data p) → ChorTy Γ (p :: Q) C₁ T → ChorTy Γ (p :: Q) C₂ T →
      ActTy Γ (.cond p u Q C₁ C₂) T
  | app  : ρ ≠ [] → T₂.loc ⊆ ρ → ValTy Γ u (.fn T₁ ρ T₂) → ValTy Γ u' T₁ →
      ActTy Γ (.app ρ u T₁.loc u') T₂

/-- `Γ; R ⊢ C : T`: only roles in `R` take part in `C`. There is no rule for runtime terms, so a well-typed
choreography is a program, and so are its branches and the bodies of its functions. -/
inductive ChorTy : List Ty → Roles → Chor → Ty → Prop
  | ret  : T.loc ⊆ R → ValTy Γ u T → ChorTy Γ R (.ret T.loc u) T
  | bind : A.roles ⊆ R → ActTy Γ A T' → ChorTy (T' :: Γ) R C T → ChorTy Γ R (.bind A C) T
end

/-- Typing for the choreographies that programs reach. The rules are the same, with one more for runtime
terms. -/
inductive RunTy : List Ty → Roles → Chor → Ty → Prop
  | ret  : T.loc ⊆ R → ValTy Γ u T → RunTy Γ R (.ret T.loc u) T
  | bind : A.roles ⊆ R → ActTy Γ A T' → RunTy (T' :: Γ) R C T → RunTy Γ R (.bind A C) T
  | rt   : RunTy Γ R K T → RunTy Γ R D T → RunTy Γ R (.rt S K D) T

/-- `Reachable C`: some well-typed program reaches `C` in zero or more steps. -/
inductive Reachable : Chor → Prop
  | refl : ChorTy Γ R C T → Reachable C
  | tail : Reachable C → Step C l C' → Reachable C'
