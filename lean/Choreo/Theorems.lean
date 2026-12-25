import Choreo.Proofs

/-!
# Results

Each theorem is stated here in full and proved in `Proofs.lean`. `C.net` is the projection of `C`.
-/

/-- Steps preserve typing. -/
theorem preservation (h : ChorTy Γ R C T) (s : Step C l C') : ChorTy Γ R C' T :=
  Proofs.preservation h s

/-- The network matches each step of the choreography, with the same label, and reaches the
projection of the choreography reached. -/
theorem completeness (h : ChorTy Γ R C T) (s : Step C l C') : C.net.Step l C'.net :=
  Proofs.completeness h s

/-- The choreography matches each step of the network, in the same sense. -/
theorem soundness (h : ChorTy Γ R C T) (s : C.net.Step l N) : ∃ C', Step C l C' ∧ N = C'.net :=
  Proofs.soundness h s

/-- A strong bisimulation with identical labels. -/
structure StrongBisimulation (E : Chor → Net → Prop) : Prop where
  forth : E C N → Step C l C' → ∃ N', N.Step l N' ∧ E C' N'
  back  : E C N → N.Step l N' → ∃ C', Step C l C' ∧ E C' N'

/-- Relating each well-typed choreography to its own projection is a strong bisimulation. -/
theorem bisimulation : StrongBisimulation fun C N => (∃ Γ R T, ChorTy Γ R C T) ∧ N = C.net where
  forth := by
    rintro C _ l C' ⟨⟨Γ, R, T, h⟩, rfl⟩ s
    exact ⟨_, completeness h s, ⟨Γ, R, T, preservation h s⟩, rfl⟩
  back := by
    rintro C _ l N' ⟨⟨Γ, R, T, h⟩, rfl⟩ s
    obtain ⟨C', s', rfl⟩ := soundness h s
    exact ⟨C', s', ⟨Γ, R, T, preservation h s'⟩, rfl⟩

/-- Every network reachable from the projection of a closed, well-typed choreography has either
finished or can step. -/
theorem deadlock_freedom (h : ChorTy [] R C T) (s : Net.Steps C.net N) :
    N.Done ∨ ∃ l N', N.Step l N' :=
  Proofs.deadlock_freedom h s
