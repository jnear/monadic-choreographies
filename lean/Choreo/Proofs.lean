import Choreo.Language

/-! # Proofs. Nothing in this file needs to be read; the results are stated in `Theorems.lean`. -/

namespace Proofs

/-! ## Substitution in local programs -/

/-- Two traversals in a row are one, whenever that holds at variables. -/
structure Comp {α β γ} (k₁ : Kit LVal α) (k₂ : Kit LVal β) (k₃ : Kit LVal γ)
    (E : (Nat → α) → (Nat → β) → (Nat → γ) → Prop) : Prop where
  val : E s t u → ∀ x, (k₁.val (s x)).trav k₂ t = k₃.val (u x)
  up  : E s t u → E (k₁.up s) (k₂.up t) (k₃.up u)

set_option linter.unusedSectionVars false
section
variable {α β γ : Type} {k₁ : Kit LVal α} {k₂ : Kit LVal β} {k₃ : Kit LVal γ}
  {E : (Nat → α) → (Nat → β) → (Nat → γ) → Prop} (c : Comp k₁ k₂ k₃ E)
include c
mutual
theorem LVal.comp (h : E s t u) : (w : LVal) → (w.trav k₁ s).trav k₂ t = w.trav k₃ u
  | .var x => by simp [LVal.trav, c.val h x]
  | .lit n | .bot => by simp [LVal.trav]
  | .fn P => by simp [LVal.trav, Proc.comp (c.up (c.up h)) P]
theorem Pre.comp (h : E s t u) : (π : Pre) → (π.trav k₁ s).trav k₂ t = π.trav k₃ u
  | .op f a b => by simp [Pre.trav, LVal.comp h a, LVal.comp h b]
  | .send q w => by simp [Pre.trav, LVal.comp h w]
  | .recv p => by simp [Pre.trav]
  | .cast Q w P₁ P₂ => by simp [Pre.trav, LVal.comp h w, Proc.comp h P₁, Proc.comp h P₂]
  | .branch p P₁ P₂ => by simp [Pre.trav, Proc.comp h P₁, Proc.comp h P₂]
  | .call w w' => by simp [Pre.trav, LVal.comp h w, LVal.comp h w']
theorem Proc.comp (h : E s t u) : (P : Proc) → (P.trav k₁ s).trav k₂ t = P.trav k₃ u
  | .ret w => by simp [Proc.trav, LVal.comp h w]
  | .bind π P => by simp [Proc.trav, Pre.comp h π, Proc.comp (c.up h) P]
end
end

abbrev upS := LVal.subKit.up
abbrev upR := LVal.renKit.up
abbrev LVal.sub (s : Nat → LVal) := LVal.trav LVal.subKit s
abbrev LVal.ren (s : Nat → Nat) := LVal.trav LVal.renKit s
abbrev Proc.ren (s : Nat → Nat) := Proc.trav LVal.renKit s

/-- Substituting for variables that are themselves. -/
theorem upS_var : upS LVal.var = LVal.var := by
  funext x; cases x <;> simp [upS, LVal.subKit, cons, LVal.trav, LVal.renKit]
mutual
theorem LVal.sub_var : (w : LVal) → LVal.sub .var w = w
  | .var x => by simp [LVal.sub, LVal.trav, LVal.subKit]
  | .lit n | .bot => by simp [LVal.sub, LVal.trav]
  | .fn P => by have := Proc.sub_var P; simp_all [LVal.sub, LVal.trav, upS_var]
theorem Pre.sub_var : (π : Pre) → π.trav LVal.subKit .var = π
  | .op f a b => by have := LVal.sub_var a; have := LVal.sub_var b; simp_all [LVal.sub, Pre.trav]
  | .send q w => by have := LVal.sub_var w; simp_all [LVal.sub, Pre.trav]
  | .recv p => by simp [Pre.trav]
  | .cast Q w P₁ P₂ => by
      have := LVal.sub_var w; have := Proc.sub_var P₁; have := Proc.sub_var P₂
      simp_all [LVal.sub, Pre.trav]
  | .branch p P₁ P₂ => by
      have := Proc.sub_var P₁; have := Proc.sub_var P₂; simp_all [Pre.trav]
  | .call w w' => by have := LVal.sub_var w; have := LVal.sub_var w'; simp_all [LVal.sub, Pre.trav]
theorem Proc.sub_var : (P : Proc) → P.sub .var = P
  | .ret w => by have := LVal.sub_var w; simp_all [LVal.sub, Proc.trav]
  | .bind π P => by have := Pre.sub_var π; have := Proc.sub_var P; simp_all [Proc.trav, upS_var]
end

theorem comp_rr : Comp LVal.renKit LVal.renKit LVal.renKit (fun s t u => ∀ x, t (s x) = u x) where
  val h x := by simp [LVal.renKit, LVal.trav, h]
  up h x := by cases x <;> simp [LVal.renKit, cons, h]
theorem comp_rs : Comp LVal.renKit LVal.subKit LVal.subKit (fun s t u => ∀ x, t (s x) = u x) where
  val h x := by simp [LVal.renKit, LVal.subKit, LVal.trav, h]
  up h x := by cases x <;> simp [LVal.renKit, LVal.subKit, cons, h]
theorem comp_sr : Comp LVal.subKit LVal.renKit LVal.subKit (fun s t u => ∀ x, LVal.ren t (s x) = u x) where
  val h x := h x
  up {s t u} h x := by
    cases x with
    | zero => rfl
    | succ x =>
      show LVal.trav _ (upR t) (LVal.trav _ Nat.succ (s x)) = LVal.trav LVal.renKit .succ (u x)
      rw [← h x, LVal.ren, LVal.comp comp_rr (s := .succ) (t := upR t) (u := .succ ∘ t) (fun _ => rfl),
        LVal.comp comp_rr (s := t) (t := .succ) (u := .succ ∘ t) (fun _ => rfl)]
theorem comp_ss : Comp LVal.subKit LVal.subKit LVal.subKit (fun s t u => ∀ x, LVal.sub t (s x) = u x) where
  val h x := h x
  up {s t u} h x := by
    cases x with
    | zero => rfl
    | succ x =>
      show LVal.trav _ (upS t) (LVal.trav _ Nat.succ (s x)) = LVal.trav LVal.renKit .succ (u x)
      rw [← h x, LVal.sub, LVal.comp comp_rs (s := .succ) (t := upS t) (u := LVal.ren .succ ∘ t) (fun _ => rfl),
        LVal.comp comp_sr (s := t) (t := .succ) (u := LVal.ren .succ ∘ t) (fun _ => rfl)]

theorem LVal.ren_sub (w : LVal) : LVal.ren s w = LVal.sub (.var ∘ s) w := by
  rw [← LVal.sub_var (LVal.ren s w)]; exact LVal.comp comp_rs (fun _ => rfl) w
theorem Proc.ren_sub (P : Proc) : Proc.ren s P = P.sub (.var ∘ s) := by
  rw [← Proc.sub_var (Proc.ren s P)]; exact Proc.comp comp_rs (fun _ => rfl) P
theorem Proc.ren_ren (P : Proc) : Proc.ren t (Proc.ren s P) = Proc.ren (t ∘ s) P :=
  Proc.comp comp_rr (fun _ => rfl) P
theorem Proc.sub_sub (P : Proc) : (P.sub s).sub t = P.sub (LVal.sub t ∘ s) :=
  Proc.comp comp_ss (fun _ => rfl) P
theorem LVal.sub_sub (w : LVal) : LVal.sub t (LVal.sub s w) = LVal.sub (LVal.sub t ∘ s) w :=
  LVal.comp comp_ss (fun _ => rfl) w

/-- `upS s x` in terms of `sub` only. -/
theorem upS_eq (s : Nat → LVal) : upS s = .var 0 .: (LVal.sub (.var ∘ .succ) ∘ s) := by
  funext x; cases x
  · rfl
  · exact LVal.ren_sub _
theorem upR_eq (s : Nat → Nat) : LVal.var ∘ upR s = upS (.var ∘ s) := by
  funext x; cases x <;> rfl

/-- Substitution under a binder, then for the bound variable. -/
theorem Proc.sub_up (P : Proc) : (P.sub (upS s)).sub (w .: t) = P.sub (w .: (LVal.sub t ∘ s)) := by
  rw [Proc.sub_sub]; congr 1; funext x
  cases x with
  | zero => rfl
  | succ x =>
    simp only [upS_eq, Function.comp, cons]
    rw [LVal.sub_sub]; rfl
theorem Proc.sub_one (P : Proc) : (P.sub (w .: .var)).sub s = P.sub (LVal.sub s w .: s) := by
  rw [Proc.sub_sub]; congr 1; funext x; cases x <;> rfl
theorem Proc.sub_two (P : Proc) :
    (P.sub (w .: w' .: .var)).sub s = P.sub (LVal.sub s w .: LVal.sub s w' .: s) := by
  rw [Proc.sub_sub]; congr 1; funext x; rcases x with _ | _ | _ <;> rfl
theorem LVal.sub_var' : LVal.sub .var ∘ s = s := funext fun _ => LVal.sub_var _

theorem Proc.andThen_sub (P Q : Proc) : (P.andThen Q).sub s = (P.sub s).andThen (Q.sub (upS s)) := by
  induction P using Proc.rec (motive_1 := fun _ => True) (motive_2 := fun _ => True) generalizing Q s with
  | ret w => simp only [Proc.andThen, Proc.trav]; rw [Proc.sub_one, Proc.sub_up, LVal.sub_var']
  | bind π P _ ih =>
    simp only [Proc.andThen, Proc.trav]; congr 1
    show (P.andThen (Proc.ren _ Q)).sub (upS s) = (P.sub (upS s)).andThen (Proc.ren _ (Q.sub (upS s)))
    rw [ih]; congr 1
    rw [Proc.ren_sub, Proc.ren_sub, Proc.sub_sub, Proc.sub_sub, upR_eq]; congr 1; funext x
    cases x with
    | zero => rfl
    | succ x =>
      show LVal.ren .succ (LVal.ren .succ (s x)) = LVal.sub _ (LVal.ren .succ (s x))
      rw [LVal.ren_sub, LVal.ren_sub, LVal.sub_sub, LVal.sub_sub]; rfl
  | _ => trivial

theorem Proc.andThen_ren (P Q : Proc) :
    Proc.ren s (P.andThen Q) = (Proc.ren s P).andThen (Proc.ren (upR s) Q) := by
  rw [Proc.ren_sub, Proc.andThen_sub, Proc.ren_sub, Proc.ren_sub, upR_eq]

theorem Proc.andThen_assoc (P Q X : Proc) :
    (P.andThen Q).andThen X = P.andThen (Q.andThen (Proc.ren (upR .succ) X)) := by
  induction P using Proc.rec (motive_1 := fun _ => True) (motive_2 := fun _ => True) generalizing Q X with
  | ret w =>
    simp only [Proc.andThen]; rw [Proc.andThen_sub]; congr 1
    rw [Proc.ren_sub, upR_eq, Proc.sub_sub, ← Proc.sub_var X, Proc.sub_sub]; congr 1; funext x
    cases x <;> rfl
  | bind π P _ ih =>
    simp only [Proc.andThen]; congr 1; rw [ih]; congr 1
    show _ = Proc.ren _ (Proc.andThen _ _)
    rw [Proc.andThen_ren]; congr 1
    show Proc.ren _ (Proc.ren _ X) = Proc.ren _ (Proc.ren _ X)
    rw [Proc.ren_ren, Proc.ren_ren]; congr 1; funext x; cases x <;> rfl
  | _ => trivial

/-! ## Local steps -/

theorem Proc.sub_up_one (P : Proc) : (P.sub (upS s)).sub (w .: .var) = P.sub (w .: s) := by
  rw [Proc.sub_up, LVal.sub_var']
theorem Proc.sub_up_two (P : Proc) :
    (P.sub (upS (upS s))).sub (w .: w' .: .var) = P.sub (w .: w' .: s) := by
  rw [Proc.sub_up]; congr 1; funext x; rcases x with _ | _ | x
  · rfl
  · rfl
  · show LVal.sub _ (LVal.ren _ _) = _
    rw [LVal.ren_sub, LVal.sub_sub]; exact LVal.sub_var _

theorem Local.to (h : Local r P l P') (e : P' = P'') : Local r P l P'' := e ▸ h

theorem Local.sub (h : Local r P l P') (s : Nat → LVal) : Local r (P.sub s) l (P'.sub s) := by
  cases h with
  | op => exact Local.to .op (by rw [Proc.sub_up_one, Proc.sub_one]; rfl)
  | call => exact Local.to .call (by rw [Proc.sub_up_two, Proc.andThen_sub, Proc.sub_two]; rfl)
  | send h => exact Local.to (.send h) (by rw [Proc.sub_up_one, Proc.sub_one]; rfl)
  | recv h => exact Local.to (.recv h) (by rw [Proc.sub_up_one, Proc.sub_one]; rfl)
  | cast => exact Local.to .cast (by rw [Proc.andThen_sub]; split <;> rfl)
  | branch h => exact Local.to (.branch h) (by rw [Proc.andThen_sub]; split <;> rfl)

theorem Proc.ren_up_one (P : Proc) : (Proc.ren (upR .succ) P).sub (upS (w .: .var)) = P := by
  rw [Proc.ren_sub, upR_eq, Proc.sub_sub]
  refine Eq.trans ?_ (Proc.sub_var P); congr 1; funext x; cases x <;> rfl

theorem Local.andThen (h : Local r P l P') (Q : Proc) : Local r (P.andThen Q) l (P'.andThen Q) := by
  cases h with
  | op => exact Local.to .op (by rw [Proc.andThen_sub]; congr 1; exact Proc.ren_up_one Q)
  | call => exact Local.to .call (by rw [Proc.andThen_assoc])
  | send h => exact Local.to (.send h) (by rw [Proc.andThen_sub]; congr 1; exact Proc.ren_up_one Q)
  | recv h => exact Local.to (.recv h) (by rw [Proc.andThen_sub]; congr 1; exact Proc.ren_up_one Q)
  | cast => exact Local.to .cast (by rw [Proc.andThen_assoc])
  | branch h => exact Local.to (.branch h) (by rw [Proc.andThen_assoc])

/-- Substituting `bot` or variables enables no step. -/
theorem Local.unsub (h : Local r (P.sub (.bot .: .var)) l P') : ∃ P'', Local r P l P'' := by
  have lit : ∀ {w n}, LVal.trav LVal.subKit (.bot .: .var) w = .lit n → w = .lit n := by
    intro w n h; cases w with
    | var x => cases x <;> cases h
    | _ => cases h <;> rfl
  have fn : ∀ {w B}, LVal.trav LVal.subKit (.bot .: .var) w = .fn B → ∃ B', w = .fn B' := by
    intro w n h; cases w with
    | var x => cases x <;> cases h
    | fn B => exact ⟨B, rfl⟩
    | _ => cases h
  cases P with
  | ret w => cases h
  | bind π P =>
    generalize e : Proc.sub _ _ = X at h
    cases h <;> cases π <;> simp [Proc.trav, Pre.trav] at e
    case op.op => obtain ⟨⟨rfl, h₁, h₂⟩, _⟩ := e; cases lit h₁; cases lit h₂; exact ⟨_, .op⟩
    case call.call => obtain ⟨⟨h₁, _⟩, _⟩ := e; obtain ⟨_, rfl⟩ := fn h₁; exact ⟨_, .call⟩
    case send.send h _ _ => obtain ⟨⟨rfl, h₁⟩, _⟩ := e; cases lit h₁; exact ⟨_, .send h⟩
    case recv.recv h _ => obtain ⟨rfl, _⟩ := e; exact ⟨_, .recv h⟩
    case cast.cast => obtain ⟨⟨rfl, h₁, _⟩, _⟩ := e; cases lit h₁; exact ⟨_, .cast⟩
    case branch.branch h _ _ _ => obtain ⟨⟨rfl, _⟩, _⟩ := e; exact ⟨_, .branch h⟩

theorem Local.det (h₁ : Local r P l P₁) (h₂ : Local r P l P₂) : P₁ = P₂ := by
  cases h₁ <;> cases h₂ <;> rfl

/-- A role that can compute or enter a call can do nothing else. -/
theorem Local.tau (h₁ : Local r P (.tau r) P₁) (h₂ : Local r P l P₂) : l = .tau r := by
  cases h₁ <;> cases h₂ <;> rfl

/-! ## Projection commutes with substitution -/

theorem Act.proj_none (h : r ∉ A.roles) : Act.proj r A = none := by
  cases A <;> simp_all [Act.roles, Act.proj]
theorem Act.proj_some (h : r ∈ A.roles) : ∃ π, Act.proj r A = some π := by
  cases A <;> simp only [Act.roles, Act.proj, List.mem_cons, List.not_mem_nil, or_false] at * <;>
    repeat' split
  all_goals simp_all
theorem Chor.proj_none (h : r ∉ A.roles) :
    (Chor.bind A C).proj r = (C.proj r).sub (.bot .: .var) := by
  simp [Chor.proj, Act.proj_none h]

structure ProjKit (r : Role) (k : Kit Val α) (k' : Kit LVal β) (E : (Nat → α) → (Nat → β) → Prop) :
    Prop where
  val : E s t → ∀ x, (k.val (s x)).proj r = k'.val (t x)
  up  : E s t → E (k.up s) (k'.up t)
  bot : ∀ t (P : Proc), (P.trav k' (k'.up t)).sub (.bot .: .var) = (P.sub (.bot .: .var)).trav k' t

section
variable {α β : Type} {k : Kit Val α} {k' : Kit LVal β} {E : (Nat → α) → (Nat → β) → Prop}
  (c : ProjKit r k k' E)
include c
mutual
theorem Val.proj_trav (h : E s t) : (u : Val) → (u.trav k s).proj r = (u.proj r).trav k' t
  | .var x => by simp [Val.trav, Val.proj, LVal.trav, c.val h x]
  | .lit n => by simp [Val.trav, Val.proj, LVal.trav]
  | .fn B => by simp [Val.trav, Val.proj, LVal.trav, Chor.proj_trav (c.up (c.up h)) B]
theorem Act.proj_trav (h : E s t) :
    (A : Act) → (A.trav k s).proj r = (A.proj r).map (Pre.trav k' t)
  | .op p f a b => by
      simp only [Act.trav, Act.proj, Val.proj_trav h a, Val.proj_trav h b]; split <;> rfl
  | .com p u q => by
      simp only [Act.trav, Act.proj, Val.proj_trav h u]; repeat' split
      all_goals rfl
  | .cond p u Q C₁ C₂ => by
      simp only [Act.trav, Act.proj, Val.proj_trav h u, Chor.proj_trav h C₁, Chor.proj_trav h C₂]
      repeat' split
      all_goals rfl
  | .app ρ u σ u' => by
      simp only [Act.trav, Act.proj, Val.proj_trav h u, Val.proj_trav h u']; repeat' split
      all_goals rfl
theorem Chor.proj_trav (h : E s t) : (C : Chor) → (C.trav k s).proj r = (C.proj r).trav k' t
  | .ret ρ u => by
      simp only [Chor.trav, Chor.proj, Proc.trav, Val.proj_trav h u]; split <;> rfl
  | .bind A C => by
      simp only [Chor.trav, Chor.proj, Act.proj_trav h A, Chor.proj_trav (c.up h) C]
      cases A.proj r
      · exact c.bot _ _
      · rfl
  | .rt S K D => by
      simp only [Chor.trav, Chor.proj, Chor.proj_trav h K, Chor.proj_trav h D]; split <;> rfl
end
end

theorem projKit_ren : ProjKit r Val.renKit LVal.renKit Eq where
  val h x := by subst h; rfl
  up h := by subst h; rfl
  bot t P := by
    show (Proc.ren (upR t) P).sub _ = Proc.ren t (P.sub _)
    rw [Proc.ren_sub, Proc.ren_sub, upR_eq, Proc.sub_up_one, Proc.sub_one]; rfl
theorem projKit_sub : ProjKit r Val.subKit LVal.subKit (fun s t => ∀ x, (s x).proj r = t x) where
  val h x := h x
  up {s t} h x := by
    cases x with
    | zero => rfl
    | succ x =>
      show (Val.trav Val.renKit .succ (s x)).proj r = LVal.trav LVal.renKit .succ (t x)
      rw [Val.proj_trav projKit_ren rfl, h x]
  bot t P := by
    show (P.sub (upS t)).sub _ = (P.sub _).sub t
    rw [Proc.sub_up_one, Proc.sub_one]; rfl

theorem Chor.proj_sub_one (C : Chor) :
    (C.sub (u .: .var)).proj r = (C.proj r).sub (u.proj r .: .var) :=
  Chor.proj_trav projKit_sub (fun x => by cases x <;> rfl) C
theorem Chor.proj_sub_two (C : Chor) :
    (C.sub (u .: u' .: .var)).proj r = (C.proj r).sub (u.proj r .: u'.proj r .: .var) :=
  Chor.proj_trav projKit_sub (fun x => by rcases x with _ | _ | _ <;> rfl) C

/-! ## Projection is local, and is `ret bot` at roles that do not take part -/

/-- `σ` and `τ` agree on the variables held at `r`. -/
def Agree (r : Role) (Γ : List Ty) (σ τ : Nat → LVal) : Prop :=
  ∀ x T, Γ[x]? = some T → r ∈ T.loc → σ x = τ x

theorem Agree.cons (h : Agree r Γ σ τ) (e : r ∈ T.loc → w = w') :
    Agree r (T :: Γ) (w .: σ) (w' .: τ) := by
  intro x T' hx hr
  cases x with
  | zero => simp at hx; subst hx; exact e hr
  | succ x => exact h x T' (by simpa using hx) hr
theorem Agree.up (h : Agree r Γ σ τ) : Agree r (T :: Γ) (upS σ) (upS τ) :=
  Agree.cons (fun x T hx hr => by simp [h x T hx hr]) (fun _ => rfl)

mutual
theorem Val.agree (h : ValTy Γ u T) (hr : r ∈ T.loc) (a : Agree r Γ σ τ) :
    LVal.sub σ (u.proj r) = LVal.sub τ (u.proj r) :=
  match u, h with
  | .var x, .var hx => a x _ hx hr
  | .lit n, .lit => by simp [Val.proj, LVal.sub, LVal.trav]
  | .fn B, .fn h => by
      have := Chor.agree h (Agree.up (Agree.up a))
      simpa [Val.proj, LVal.sub, LVal.trav] using this
theorem Act.agree (h : ActTy Γ A T) (a : Agree r Γ σ τ) :
    (A.proj r).map (Pre.trav LVal.subKit σ) = (A.proj r).map (Pre.trav LVal.subKit τ) :=
  match A, h with
  | .op p f u₁ u₂, h => by
      cases h with | op h₁ h₂ => ?_
      simp only [Act.proj]; split
      · subst_vars
        have := Val.agree h₁ (by simp [Ty.loc]) a; have := Val.agree h₂ (by simp [Ty.loc]) a
        simp_all [LVal.sub, Pre.trav]
      · rfl
  | .com p u q, h => by
      cases h with | com _ hu => ?_
      simp only [Act.proj]; repeat' split
      · subst_vars; have := Val.agree hu (by simp [Ty.loc]) a; simp_all [LVal.sub, Pre.trav]
      all_goals rfl
  | .cond p u Q C₁ C₂, .cond h h₁ h₂ => by
      have h₁ := Chor.agree h₁ a; have h₂ := Chor.agree h₂ a
      simp only [Act.proj]; repeat' split
      · subst_vars; have := Val.agree h (by simp [Ty.loc]) a; simp_all [LVal.sub, Pre.trav]
      · simp_all [Pre.trav]
      · rfl
  | .app ρ u σ u', h => by
      cases h with | app _ _ h h' => ?_
      simp only [Act.proj]; split
      · next hr =>
        have := Val.agree h hr a
        split
        · next hr' => have := Val.agree h' hr' a; simp_all [LVal.sub, Pre.trav]
        · simp_all [LVal.sub, Pre.trav, LVal.trav]
      · rfl
theorem Chor.agree (h : ChorTy Γ R C T) (a : Agree r Γ σ τ) : (C.proj r).sub σ = (C.proj r).sub τ :=
  match C, h with
  | .ret ρ u, h => by
      cases h with | ret _ h => ?_
      simp only [Chor.proj]; split
      · next hr => have := Val.agree h hr a; simp_all [LVal.sub, Proc.trav]
      · rfl
  | .bind A C, .bind _ hA h => by
      have e := Act.agree hA a
      simp only [Chor.proj]; split <;> simp_all
      · have := Chor.agree h (Agree.up a); simp_all [Proc.trav]
      · rw [Proc.sub_one, Proc.sub_one]; exact Chor.agree h (a.cons fun _ => rfl)
end

theorem Run.agree (h : RunTy Γ R C T) (a : Agree r Γ σ τ) : (C.proj r).sub σ = (C.proj r).sub τ :=
  match C, h with
  | .ret ρ u, h => by cases h with | ret hR h => exact Chor.agree (.ret hR h) a
  | .bind A C, .bind _ hA h => by
      have e := Act.agree hA a
      simp only [Chor.proj]; split <;> simp_all
      · have := Run.agree h (Agree.up a); simp_all [Proc.trav]
      · rw [Proc.sub_one, Proc.sub_one]; exact Run.agree h (a.cons fun _ => rfl)
  | .rt S K D, .rt hK hD => by
      simp only [Chor.proj]; split
      · exact Run.agree hK a
      · exact Run.agree hD a

/-- A role that does not hold a variable does not depend on its value. -/
theorem Run.agree_one (h : RunTy (T' :: Γ) R C T) (hr : r ∉ T'.loc) (w w' : LVal) :
    (C.proj r).sub (w .: .var) = (C.proj r).sub (w' .: .var) :=
  Run.agree h (Agree.cons (fun _ _ _ _ => rfl) (fun h => absurd h hr))

theorem Chor.erase (h : ChorTy Γ R C T) (hr : r ∉ R) : C.proj r = .ret .bot :=
  match C, h with
  | .ret ρ u, h => by cases h with | ret hR _ => simp [Chor.proj, show r ∉ T.loc from fun h => hr (hR h)]
  | .bind A C, .bind hR _ h => by
      rw [Chor.proj_none (fun h => hr (hR h)), Chor.erase h hr]; simp [Proc.trav, LVal.trav]

theorem Chor.loc (h : ChorTy Γ R C T) : T.loc ⊆ R :=
  match C, h with
  | .ret _ _, h => by cases h with | ret h _ => exact h
  | .bind _ _, .bind _ _ h => Chor.loc h
theorem Act.loc (h : ActTy Γ A T) : T.loc ⊆ A.roles := by
  cases h with
  | op => simp [Ty.loc, Act.roles]
  | com => simp [Ty.loc, Act.roles]
  | cond _ h => exact Chor.loc h
  | app _ h => exact h

/-! ## Typing is preserved by substitution and bind -/

structure TyKit (k : Kit Val α) (E : List Ty → List Ty → (Nat → α) → Prop) : Prop where
  val : E Γ Δ s → Γ[x]? = some T → ValTy Δ (k.val (s x)) T
  up  : E Γ Δ s → E (T :: Γ) (T :: Δ) (k.up s)

section
variable {α : Type} {k : Kit Val α} {E : List Ty → List Ty → (Nat → α) → Prop} (c : TyKit k E)
include c
mutual
theorem Val.ty_trav (e : E Γ Δ s) (h : ValTy Γ u T) : ValTy Δ (u.trav k s) T :=
  match u, h with
  | .var x, .var hx => by rw [Val.trav]; exact c.val e hx
  | .lit n, .lit => .lit
  | .fn B, .fn h => .fn (Chor.ty_trav (c.up (c.up e)) h)
theorem Act.ty_trav (e : E Γ Δ s) (h : ActTy Γ A T) : ActTy Δ (A.trav k s) T :=
  match A, h with
  | .op p f u₁ u₂, h => by
      cases h with | op h₁ h₂ => exact .op (Val.ty_trav e h₁) (Val.ty_trav e h₂)
  | .com p u q, h => by cases h with | com hp hu => exact .com hp (Val.ty_trav e hu)
  | .cond p u Q C₁ C₂, .cond h h₁ h₂ =>
      .cond (Val.ty_trav e h) (Chor.ty_trav e h₁) (Chor.ty_trav e h₂)
  | .app ρ u σ u', h => by
      cases h with | app hn hl h h' => exact .app hn hl (Val.ty_trav e h) (Val.ty_trav e h')
theorem Chor.ty_trav (e : E Γ Δ s) (h : ChorTy Γ R C T) : ChorTy Δ R (C.trav k s) T :=
  match C, h with
  | .ret ρ u, h => by cases h with | ret hR h => exact .ret hR (Val.ty_trav e h)
  | .bind A C, .bind hR hA h =>
      .bind (by cases A <;> exact hR) (Act.ty_trav e hA) (Chor.ty_trav (c.up e) h)
end
theorem Run.ty_trav (e : E Γ Δ s) (h : RunTy Γ R C T) : RunTy Δ R (C.trav k s) T :=
  match C, h with
  | .ret ρ u, h => by cases h with | ret hR h => exact .ret hR (Val.ty_trav c e h)
  | .bind A C, .bind hR hA h =>
      .bind (by cases A <;> exact hR) (Act.ty_trav c e hA) (Run.ty_trav (c.up e) h)
  | .rt S K D, .rt hK hD => .rt (Run.ty_trav e hK) (Run.ty_trav e hD)
end

theorem tyKit_ren : TyKit Val.renKit (fun Γ Δ s => ∀ x T, Γ[x]? = some T → Δ[s x]? = some T) where
  val e hx := .var (e _ _ hx)
  up e x T hx := by
    cases x with
    | zero => exact hx
    | succ x => exact e x T hx
theorem tyKit_sub : TyKit Val.subKit (fun Γ Δ s => ∀ x T, Γ[x]? = some T → ValTy Δ (s x) T) where
  val e hx := e _ _ hx
  up e x T hx := by
    cases x with
    | zero => exact .var hx
    | succ x => exact Val.ty_trav tyKit_ren (fun _ _ h => h) (e x T hx)

theorem Run.ty_sub_one (h : RunTy (T' :: Γ) R C T) (hu : ValTy Γ u T') :
    RunTy Γ R (C.sub (u .: .var)) T :=
  Run.ty_trav tyKit_sub (fun x T hx => by
    cases x with
    | zero => cases hx; exact hu
    | succ x => exact .var hx) h
theorem Chor.ty_sub_two (h : ChorTy (T₁ :: T₂ :: Γ) R C T) (h₁ : ValTy Γ u₁ T₁) (h₂ : ValTy Γ u₂ T₂) :
    ChorTy Γ R (C.sub (u₁ .: u₂ .: .var)) T :=
  Chor.ty_trav tyKit_sub (fun x T hx => by
    rcases x with _ | _ | x
    · cases hx; exact h₁
    · cases hx; exact h₂
    · exact .var hx) h
/-- Weakening below the most recent variable. -/
theorem Run.ty_up (h : RunTy (T' :: Γ) R C T) :
    RunTy (T' :: T'' :: Γ) R (C.trav Val.renKit (Val.renKit.up .succ)) T :=
  Run.ty_trav tyKit_ren (fun x T hx => by cases x <;> exact hx) h

theorem Chor.ty_mono (h : ChorTy Γ R C T) (hR : R ⊆ R') : ChorTy Γ R' C T :=
  match C, h with
  | .ret _ _, h => by cases h with | ret h hu => exact .ret (fun _ h' => hR (h h')) hu
  | .bind _ _, .bind h hA hC => .bind (fun _ h' => hR (h h')) hA (Chor.ty_mono hC hR)

/-- Projection commutes with derived bind. -/
theorem Chor.proj_andThen (h₁ : ChorTy Γ R C₁ T') (h₂ : RunTy (T' :: Γ) R' C₂ T) :
    (C₁.andThen C₂).proj r = (C₁.proj r).andThen (C₂.proj r) :=
  match C₁, h₁ with
  | .ret ρ u, h => by
    cases h with | ret _ _ => ?_
    simp only [Chor.andThen, Chor.proj_sub_one, Chor.proj, Proc.andThen]
    split
    · rfl
    · next hr => exact Run.agree_one h₂ hr _ _
  | .bind A C, .bind _ _ h => by
    simp only [Chor.andThen, Chor.proj, Chor.proj_andThen h (Run.ty_up h₂)]
    rw [Chor.proj_trav projKit_ren rfl]
    split
    · rfl
    · rw [Proc.andThen_sub]; congr 1; exact Proc.ren_up_one _

theorem Chor.ty_andThen (h₁ : ChorTy Γ R C₁ T') (h₂ : RunTy (T' :: Γ) R C₂ T) :
    RunTy Γ R (C₁.andThen C₂) T :=
  match C₁, h₁ with
  | .ret ρ u, h => by cases h with | ret _ hu => exact Run.ty_sub_one h₂ hu
  | .bind A C, .bind hR hA h => .bind hR hA (Chor.ty_andThen h (Run.ty_up h₂))

theorem runtime (h : ChorTy Γ R C T) : RunTy Γ R C T :=
  match C, h with
  | .ret _ _, h => by cases h with | ret hR h => exact .ret hR h
  | .bind _ _, .bind hR hA h => .bind hR hA (runtime h)

/-! ## Entering a call -/

/-- The choreography that a call unfolds to. -/
abbrev unfold (B : Chor) (u : Val) (C : Chor) := (B.sub (u .: .fn B .: .var)).andThen C

theorem call_inv (h : RunTy Γ R (.bind (.app ρ (.fn B) σ u) C) T) :
    ∃ T₁ T₂, σ = T₁.loc ∧ ρ ⊆ R ∧ T₂.loc ⊆ ρ ∧ ValTy Γ (.fn B) (.fn T₁ ρ T₂) ∧ ValTy Γ u T₁ ∧
      ChorTy (T₁ :: .fn T₁ ρ T₂ :: Γ) ρ B T₂ ∧ RunTy (T₂ :: Γ) R C T := by
  cases h with | bind hR hA hC => cases hA with | app _ hl h h' => cases h with | fn hB =>
    exact ⟨_, _, rfl, hR, hl, .fn hB, h', hB, hC⟩

theorem ty_unfold (h : RunTy Γ R (.bind (.app ρ (.fn B) σ u) C) T) : RunTy Γ R (unfold B u C) T := by
  obtain ⟨T₁, T₂, rfl, hR, _, hf, hu, hB, hC⟩ := call_inv h
  exact Chor.ty_andThen (Chor.ty_mono (Chor.ty_sub_two hB hu hf) hR) hC

/-- A participant that enters a call continues as the projection of the unfolded call. -/
theorem enter_in (h : RunTy Γ R (.bind (.app ρ (.fn B) σ u) C) T) (hr : r ∈ ρ) :
    Local r (Chor.proj r (.bind (.app ρ (.fn B) σ u) C)) (.tau r) ((unfold B u C).proj r) := by
  obtain ⟨T₁, T₂, rfl, hR, _, hf, hu, hB, hC⟩ := call_inv h
  rw [Chor.proj_andThen (Chor.ty_sub_two hB hu hf) hC, Chor.proj_sub_two]
  simp only [Chor.proj, Act.proj, ite_eq_left hr, Val.proj]
  refine Local.to .call ?_
  congr 1; split
  · rfl
  · next h' =>
    exact Chor.agree hB (.cons (.cons (fun _ _ _ _ => rfl) fun _ => rfl) fun h => absurd h h')

/-- Other roles do not see the difference. -/
theorem enter_out (h : RunTy Γ R (.bind (.app ρ (.fn B) σ u) C) T) (hr : r ∉ ρ) :
    (unfold B u C).proj r = Chor.proj r (.bind (.app ρ (.fn B) σ u) C) := by
  obtain ⟨T₁, T₂, rfl, hR, _, hf, hu, hB, hC⟩ := call_inv h
  have hB' := Chor.ty_sub_two hB hu hf
  rw [Chor.proj_andThen hB' hC, Chor.erase hB' hr, Chor.proj_none (by exact hr)]; rfl

theorem mem_without {S : Roles} : q ∈ S.without r ↔ q ∈ S ∧ q ≠ r := by
  simp [Roles.without]

/-- Leaving out the finished runtime term does not affect projection or typing. -/
theorem proj_pending : (S : Roles) → (Chor.pending S K D).proj r = (Chor.rt S K D).proj r
  | [] => by simp [Chor.pending, Chor.proj]
  | _ :: _ => rfl
theorem ty_pending (hK : RunTy Γ R K T) (hD : RunTy Γ R D T) : (S : Roles) → RunTy Γ R (.pending S K D) T
  | [] => hD
  | _ :: _ => .rt hK hD

/-! ## The invariant on runtime terms

In every reachable `rt S K D`, each role in `S` can enter `K`, and then it is at `D`. -/

def Inv : Chor → Prop
  | .ret _ _  => True
  | .bind _ C => Inv C
  | .rt S K D => Inv K ∧ Inv D ∧ ∀ q ∈ S, Local q (K.proj q) (.tau q) (D.proj q)

theorem Inv.pending : {S : Roles} → Inv (.rt S K D) → Inv (.pending S K D)
  | [], h => h.2.1
  | _ :: _, h => h

/-- Traversals preserve the invariant if they act on each projection as a substitution. -/
theorem Inv.trav {k : Kit Val α} (p : ∀ s r, ∃ t, ∀ C : Chor, (C.trav k s).proj r = (C.proj r).sub t) :
    (C : Chor) → (s : Nat → α) → Inv C → Inv (C.trav k s)
  | .ret _ _, _, _ => by simp [Chor.trav, Inv]
  | .bind _ C, s, h => by simp only [Chor.trav, Inv] at *; exact Inv.trav p C _ h
  | .rt S K D, s, ⟨hK, hD, h⟩ => by
      simp only [Chor.trav, Inv]
      refine ⟨Inv.trav p K s hK, Inv.trav p D s hD, fun q hq => ?_⟩
      obtain ⟨t, ht⟩ := p s q; rw [ht, ht]; exact Local.sub (h q hq) t
theorem Inv.ren (h : Inv C) : Inv (C.trav Val.renKit s) :=
  Inv.trav (fun _ _ => ⟨_, fun C => (Chor.proj_trav projKit_ren rfl C).trans (Proc.ren_sub _)⟩) C s h
theorem Inv.sub (h : Inv C) : Inv (C.sub s) :=
  Inv.trav (fun _ _ => ⟨_, Chor.proj_trav projKit_sub (fun _ => rfl)⟩) C s h

theorem Inv.program (h : ChorTy Γ R C T) : Inv C :=
  match C, h with
  | .ret _ _, _ => trivial
  | .bind _ C, .bind _ _ h => (Inv.program h : Inv C)
theorem Inv.andThen (h₁ : ChorTy Γ R C₁ T) (h₂ : Inv C₂) : Inv (C₁.andThen C₂) :=
  match C₁, h₁ with
  | .ret _ _, _ => Inv.sub h₂
  | .bind _ C, .bind _ _ h => (Inv.andThen h (Inv.ren h₂) : Inv (C.andThen _))
theorem Inv.unfold (h : RunTy Γ R (.bind (.app ρ (.fn B) σ u) C) T) (i : Inv C) :
    Inv (Proofs.unfold B u C) := by
  obtain ⟨T₁, T₂, rfl, _, _, hf, hu, hB, _⟩ := call_inv h
  exact Inv.andThen (Chor.ty_sub_two hB hu hf) i

/-! ## Main results -/

/-- A role that takes no part in `A` does not see its result. -/
theorem skip (hA : ActTy Γ A T') (hC : RunTy (T' :: Γ) R C T) (hr : r ∉ A.roles) :
    (C.sub (u .: .var)).proj r = (Chor.bind A C).proj r := by
  rw [Chor.proj_sub_one, Chor.proj_none hr]
  exact Run.agree_one hC (fun h => hr (Act.loc hA h)) _ _

theorem complete (h : RunTy Γ R C T) (i : Inv C) (s : Step C l C') : C.net.Step l C'.net := by
  intro r
  show if _ then Local r (C.proj r) l (C'.proj r) else C'.proj r = C.proj r
  induction s generalizing Γ R T with
  | op =>
    cases h with | bind _ hA hC => ?_
    split
    · next hr =>
      simp only [Label.roles, List.mem_singleton] at hr; subst hr
      rw [Chor.proj_sub_one]; simp only [Chor.proj, Act.proj, Val.proj, ite_true]; exact .op
    · next hr => exact skip hA hC hr
  | @com p n q C =>
    cases h with | bind _ hA hC => ?_
    split
    · next hr =>
      obtain ⟨hpq, hC'⟩ : p ≠ q ∧ RunTy (.data q :: Γ) R C T := by
        cases hA; exact ⟨by assumption, hC⟩
      simp only [Label.roles, List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [Chor.proj_sub_one]
      by_cases e : r = p
      · subst e; simp only [Chor.proj, Act.proj, Val.proj, ite_true]
        exact Local.to (.send hpq.symm) (Run.agree_one hC' (by simpa [Ty.loc] using hpq) _ _)
      · have e' := hr.resolve_left e; subst e'
        simp only [Chor.proj, Act.proj, Val.proj, ite_eq_right e, ite_true]; exact .recv hpq
    · next hr => exact skip hA hC hr
  | @cond p n Q C₁ C₂ C =>
    cases h with | @bind _ _ _ T'' _ _ hR hA hC => ?_
    cases hA with | cond hu h₁ h₂ => ?_
    have h' : ChorTy Γ (p :: Q) (if n ≠ 0 then C₁ else C₂) T'' := by split <;> assumption
    have e : ∀ r, Chor.proj r (if n ≠ 0 then C₁ else C₂) =
      if n ≠ 0 then C₁.proj r else C₂.proj r := by intro r; split <;> rfl
    rw [Chor.proj_andThen h' hC]
    split
    · next hr =>
      rw [e]
      by_cases e : r = p
      · subst e; simp only [Chor.proj, Act.proj, Val.proj, ite_true]; exact .cast
      · have hr : r ∈ Q := (List.mem_cons.1 hr).resolve_left e
        simp only [Chor.proj, Act.proj, ite_eq_right e, ite_eq_left hr]; exact .branch (Ne.symm e)
    · next hr => rw [Chor.erase h' hr, Chor.proj_none (by exact hr)]; rfl
  | @call r' ρ K B σ u C hr' e =>
    subst e; rw [proj_pending]
    simp only [Label.roles, List.mem_singleton]
    split
    · next e => subst e; simpa [Chor.proj, mem_without] using enter_in h hr'
    · next e =>
      simp only [Chor.proj.eq_3, mem_without, e, ne_eq, not_false_eq_true, and_true]
      split
      · rfl
      · next hr => exact enter_out h hr
  | @enter r' S K D hr' =>
    rw [proj_pending]
    simp only [Label.roles, List.mem_singleton]
    split
    · next e => subst e; simpa [Chor.proj, mem_without, hr'] using i.2.2 r hr'
    · next e => simp [Chor.proj, mem_without, e]
  | inside s hS ih =>
    cases h with | rt _ hD => ?_
    have := ih hD i.2.1
    split
    · next hr => simpa [Chor.proj, hS r hr, hr] using this
    · next hr => simp only [hr, ite_false] at this; simp [Chor.proj, this]
  | delay s hA ih =>
    cases h with | bind _ hA' hC => ?_
    have := ih hC i
    split
    · next hr =>
      rw [Chor.proj_none (hA r hr), Chor.proj_none (hA r hr)]
      exact Local.sub (by simpa [hr] using this) _
    · next hr => simp only [hr, ite_false] at this; simp [Chor.proj, this]

theorem preservation (h : RunTy Γ R C T) (s : Step C l C') : RunTy Γ R C' T := by
  induction s generalizing Γ R T with
  | op => cases h with | bind _ hA hC => cases hA; exact Run.ty_sub_one hC .lit
  | com => cases h with | bind _ hA hC => cases hA; exact Run.ty_sub_one hC .lit
  | cond =>
    cases h with | bind hR hA hC => ?_
    cases hA with | cond _ h₁ h₂ => ?_
    exact Chor.ty_andThen (Chor.ty_mono (by split <;> assumption) hR) hC
  | call _ e => subst e; exact ty_pending h (ty_unfold h) _
  | enter _ => cases h with | rt hK hD => exact ty_pending hK hD _
  | inside _ _ ih => cases h with | rt hK hD => exact .rt hK (ih hD)
  | delay _ _ ih => cases h with | bind hR hA hC => exact .bind hR hA (ih hC)

theorem Inv.step (h : RunTy Γ R C T) (i : Inv C) (s : Step C l C') : Inv C' := by
  induction s generalizing Γ R T with
  | op | com => exact Inv.sub i
  | @cond _ n _ C₁ C₂ =>
    cases h with | bind _ hA _ => ?_
    cases hA with | @cond _ _ _ _ _ _ T' _ h₁ h₂ => ?_
    split
    · exact Inv.andThen h₁ i
    · exact Inv.andThen h₂ i
  | call _ e => subst e; exact Inv.pending ⟨i, Inv.unfold h i, fun q hq => enter_in h (mem_without.1 hq).1⟩
  | enter _ => exact Inv.pending ⟨i.1, i.2.1, fun q hq => i.2.2 q (mem_without.1 hq).1⟩
  | inside s hl ih =>
    cases h with | rt hK hD => ?_
    refine ⟨i.1, ih hD i.2.1, fun q hq => ?_⟩
    have := complete hD i.2.1 s q
    rw [ite_eq_right (fun h => hl q h hq)] at this
    exact Local.to (i.2.2 q hq) this.symm
  | delay _ _ ih => cases h with | bind _ _ hC => exact ih hC i

theorem Label.roles_ne : (l : Label) → ∃ r, r ∈ l.roles
  | .tau p | .com p _ _ | .cast p _ _ => ⟨p, by simp [Label.roles]⟩

theorem proj_lit (h : Val.proj r u = .lit n) : u = .lit n := by cases u <;> cases h; rfl
theorem proj_fn (h : Val.proj r u = .fn P) : ∃ B, u = .fn B := by
  cases u <;> cases h; exact ⟨_, rfl⟩

/-- If every role of `l` can take its part, then the choreography has a step `l`. -/
theorem enabled (h : RunTy Γ R C T) (i : Inv C) (hl : ∀ r ∈ l.roles, ∃ P, Local r (C.proj r) l P) :
    ∃ C', Step C l C' :=
  match C, h with
  | .ret ρ u, _ => by
    obtain ⟨r, hr⟩ := Label.roles_ne l; obtain ⟨_, h⟩ := hl r hr; cases h
  | .rt S K D, .rt hK hD => by
    by_cases hd : ∀ r ∈ l.roles, r ∉ S
    · obtain ⟨D', s⟩ := enabled hD i.2.1 fun r hr => by simpa [Chor.proj, hd r hr] using hl r hr
      exact ⟨_, .inside s hd⟩
    · simp only [Classical.not_forall, Classical.not_not] at hd
      obtain ⟨r, hr, hr'⟩ := hd
      obtain ⟨_, h⟩ := hl r hr
      simp only [Chor.proj, ite_eq_left hr'] at h
      rw [Local.tau (i.2.2 r hr') h]; exact ⟨_, .enter hr'⟩
  | .bind A C, .bind _ hA hC => by
    by_cases hd : ∀ r ∈ l.roles, r ∉ A.roles
    · obtain ⟨C', s⟩ := enabled hC i fun r hr => by
        obtain ⟨P, h⟩ := hl r hr; rw [Chor.proj_none (hd r hr)] at h; exact Local.unsub h
      exact ⟨_, .delay s hd⟩
    · simp only [Classical.not_forall, Classical.not_not] at hd
      obtain ⟨r, hr, hr'⟩ := hd
      obtain ⟨_, h⟩ := hl r hr
      cases A with
      | op p f u₁ u₂ =>
        simp only [Act.roles, List.mem_singleton] at hr'; subst hr'
        simp only [Chor.proj, Act.proj, ite_true] at h
        generalize e₁ : u₁.proj r = w₁ at h; generalize e₂ : u₂.proj r = w₂ at h
        cases h; cases proj_lit e₁; cases proj_lit e₂; exact ⟨_, .op⟩
      | com p u q =>
        have sender : ∀ {v q'}, l = .com p v q' → ∃ C', Step (.bind (.com p u q) C) l C' := by
          intro v q' e; subst e
          obtain ⟨_, h⟩ := hl p (by simp [Label.roles])
          simp only [Chor.proj, Act.proj, ite_true] at h
          generalize e : u.proj p = w at h
          cases h; cases proj_lit e; exact ⟨_, .com⟩
        by_cases e : r = p
        · subst e; simp only [Chor.proj, Act.proj, ite_true] at h
          generalize u.proj r = w at h; cases h; exact sender rfl
        · simp only [Act.roles, List.mem_cons, List.not_mem_nil, or_false, e, false_or] at hr'
          subst hr'; simp only [Chor.proj, Act.proj, ite_eq_right e, ite_true] at h
          cases h; exact sender rfl
      | cond p u Q C₁ C₂ =>
        have sender : ∀ {v Q'}, l = .cast p v Q' → ∃ C', Step (.bind (.cond p u Q C₁ C₂) C) l C' := by
          intro v q' e; subst e
          obtain ⟨_, h⟩ := hl p (by simp [Label.roles])
          simp only [Chor.proj, Act.proj, ite_true] at h
          generalize e : u.proj p = w at h
          cases h; cases proj_lit e; exact ⟨_, .cond⟩
        by_cases e : r = p
        · subst e; simp only [Chor.proj, Act.proj, ite_true] at h
          generalize u.proj r = w at h; cases h; exact sender rfl
        · have hQ : r ∈ Q := (List.mem_cons.1 hr').resolve_left e
          simp only [Chor.proj, Act.proj, ite_eq_right e, ite_eq_left hQ] at h
          cases h; exact sender rfl
      | app ρ u σ u' =>
        have hr' : r ∈ ρ := hr'
        simp only [Chor.proj, Act.proj, ite_eq_left hr'] at h
        generalize e : u.proj r = w at h
        cases h; obtain ⟨B, rfl⟩ := proj_fn e; exact ⟨_, .call hr' rfl⟩

theorem progress (h : RunTy Γ R C T) (hΓ : Γ = []) :
    (∀ r, ∃ w, C.proj r = .ret w) ∨ ∃ l C', Step C l C' :=
  match C, h with
  | .ret ρ u, _ => .inl fun r => ⟨_, rfl⟩
  | .bind A C, .bind _ hA _ => by
    subst hΓ
    have lit : ∀ {u p}, ValTy [] u (.data p) → ∃ n, u = .lit n := by
      intro u p h; cases h with
      | var h => cases h
      | lit => exact ⟨_, rfl⟩
    right
    cases hA with
    | op h₁ h₂ => obtain ⟨_, rfl⟩ := lit h₁; obtain ⟨_, rfl⟩ := lit h₂; exact ⟨_, _, .op⟩
    | com _ h => obtain ⟨_, rfl⟩ := lit h; exact ⟨_, _, .com⟩
    | cond h => obtain ⟨_, rfl⟩ := lit h; exact ⟨_, _, .cond⟩
    | app hn _ h =>
      obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hn
      cases h with
      | var h => cases h
      | fn => exact ⟨_, _, .call hr rfl⟩
  | .rt S K D, .rt _ hD => by
    by_cases hS : S = []
    · subst hS
      rcases progress hD hΓ with h | ⟨l, D', s⟩
      · left; simpa [Chor.proj] using h
      · exact .inr ⟨l, _, .inside s (by simp)⟩
    · obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hS
      exact .inr ⟨_, _, .enter hr⟩

theorem reachable_inv (h : Reachable C) : ∃ Γ R T, RunTy Γ R C T ∧ Inv C := by
  induction h with
  | refl h => exact ⟨_, _, _, runtime h, Inv.program h⟩
  | tail _ s ih => obtain ⟨_, _, _, h, i⟩ := ih; exact ⟨_, _, _, preservation h s, Inv.step h i s⟩

theorem completeness (h : Reachable C) (s : Step C l C') : C.net.Step l C'.net :=
  have ⟨_, _, _, h, i⟩ := reachable_inv h; complete h i s

theorem soundness (h : Reachable C) (s : C.net.Step l N) : ∃ C', Step C l C' ∧ N = C'.net := by
  obtain ⟨_, _, _, h, i⟩ := reachable_inv h
  obtain ⟨C', s'⟩ := enabled h i fun r hr => ⟨N r, by have := s r; rwa [ite_eq_left hr] at this⟩
  refine ⟨C', s', funext fun r => ?_⟩
  have h₁ := s r; have h₂ := complete h i s' r
  split at h₁ <;> simp_all
  exact Local.det h₁ h₂

theorem deadlock_freedom (h : ChorTy [] R C T) (s : Net.Steps C.net N) :
    N.Done ∨ ∃ l N', N.Step l N' := by
  have : ∃ C', Reachable C' ∧ RunTy [] R C' T ∧ Inv C' ∧ N = C'.net := by
    induction s with
    | refl => exact ⟨C, .refl h, runtime h, Inv.program h, rfl⟩
    | tail _ s ih =>
      obtain ⟨C', hr, h', i, rfl⟩ := ih; obtain ⟨C'', s', rfl⟩ := soundness hr s
      exact ⟨C'', hr.tail s', preservation h' s', Inv.step h' i s', rfl⟩
  obtain ⟨C', _, h', i, rfl⟩ := this
  exact (progress h' rfl).imp id fun ⟨l, C'', s⟩ => ⟨l, _, complete h' i s⟩

end Proofs
