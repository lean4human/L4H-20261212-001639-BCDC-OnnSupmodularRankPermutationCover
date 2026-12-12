import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact ∀ m n : ℕ, 0 < m → m ≤ n →
    let d := m * n
    let RankArray := (Fin m × Fin n) ≃ Fin d
    let isSupmodular {α : Type} [Add α] [LE α]
        (x : Fin d → α) (σ : RankArray) : Prop :=
      ∀ (i r : Fin m) (j s : Fin n), i < r → j < s →
        x (σ (i, s)) + x (σ (r, j)) ≤ x (σ (i, j)) + x (σ (r, s))
    let bound := 2 ^ d * Nat.factorial d
    let grid : Finset (Fin d → Fin (bound + 1)) :=
      Finset.univ.filter (fun x => Monotone x)
    let countAvoiding (samples : Finset (Fin d → Fin (bound + 1))) : ℕ :=
      (Finset.univ.filter fun σ : RankArray =>
        ∀ x ∈ samples, ¬ isSupmodular (fun t => (x t).val) σ).card
    let coverCount (k : ℕ) : ℤ :=
      Finset.sum grid.powerset fun samples =>
        (-1 : ℤ) ^ samples.card * (↑(Nat.choose (countAvoiding samples) k) : ℤ)
    let rankCount := Nat.factorial d
    let finiteValue := ((Finset.range rankCount).filter (fun k => coverCount k = 0)).card
    let value : WithTop ℕ :=
      if coverCount rankCount = 0 then ⊤ else (↑finiteValue : WithTop ℕ)
    ∀ k : ℕ, value ≤ (k : WithTop ℕ) ↔
      ∃ S : Finset RankArray, S.card ≤ k ∧
        ∀ x : Fin d → ℝ, Monotone x → ∃ σ ∈ S, isSupmodular x σ
