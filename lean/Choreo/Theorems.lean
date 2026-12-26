import Choreo.Proofs

/-!
# Results

Each theorem is stated here in full and proved in `Proofs.lean`. `C.net` is the projection of `C`.
-/

/-- Every well-typed program is well-typed as a runtime choreography, and steps preserve typing. -/
theorem runtime (h : ChorTy Γ R C T) : RunTy Γ R C T := Proofs.runtime h
theorem preservation (h : RunTy Γ R C T) (s : Step C l C') : RunTy Γ R C' T :=
  Proofs.preservation h s

/-- The network matches each step of the choreography, with the same label, and reaches the
projection of the choreography reached. -/
theorem completeness (h : Reachable C) (s : Step C l C') : C.net.Step l C'.net :=
  Proofs.completeness h s

/-- The choreography matches each step of the network, in the same sense. -/
theorem soundness (h : Reachable C) (s : C.net.Step l N) : ∃ C', Step C l C' ∧ N = C'.net :=
  Proofs.soundness h s

/-- A strong bisimulation with identical labels. -/
structure StrongBisimulation (E : Chor → Net → Prop) : Prop where
  forth : E C N → Step C l C' → ∃ N', N.Step l N' ∧ E C' N'
  back  : E C N → N.Step l N' → ∃ C', Step C l C' ∧ E C' N'

/-- Relating each well-typed program, and everything it reaches, to its own projection is a strong
bisimulation. -/
theorem bisimulation : StrongBisimulation fun C N => Reachable C ∧ N = C.net where
  forth := by
    rintro C _ l C' ⟨h, rfl⟩ s
    exact ⟨_, completeness h s, h.tail s, rfl⟩
  back := by
    rintro C _ l N' ⟨h, rfl⟩ s
    obtain ⟨C', s', rfl⟩ := soundness h s
    exact ⟨C', s', h.tail s', rfl⟩

/-- Every network reachable from the projection of a closed, well-typed program has either finished or
can step. -/
theorem deadlock_freedom (h : ChorTy [] R C T) (s : Net.Steps C.net N) :
    N.Done ∨ ∃ l N', N.Step l N' :=
  Proofs.deadlock_freedom h s
