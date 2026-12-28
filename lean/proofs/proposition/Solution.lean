import Target
import OnnCover

open Finset Onn

theorem wishpool_solution : wishpool_target_prop := by
  classical
  unfold wishpool_target_prop
  intro m n hm hmn d A supm B G avoidCount C N finiteVal value k
  let Y := Fin d → Fin (B + 1)
  let R (x : Y) (σ : A) : Prop := supm (fun j => (x j).val) σ
  have cardA : N = Fintype.card A := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      (Fintype.card_equiv (finProdFinEquiv (m := m) (n := n))).symm
  have ha (T : Finset Y) : avoidCount T = (avoid R T).card := by
    apply congrArg Finset.card
    apply Finset.ext
    intro a
    simp only [avoid, mem_filter, R]
    exact Iff.rfl
  have hc : C = Onn.count G R := by
    funext j
    dsimp only [C, Onn.count]
    simp_rw [ha]
  have hv : value ≤ (k : WithTop ℕ) ↔ ∃ S, S.card ≤ k ∧ covers G R S := by
    dsimp only [value, finiteVal]
    rw [hc]
    exact threshold G R N cardA k
  refine hv.trans ?_
  constructor
  · rintro ⟨S, hS, hs⟩
    refine ⟨S, hS, fun x hx => ?_⟩
    have hd : 0 < d := Nat.mul_pos hm (hm.trans_le hmn)
    obtain ⟨y, hy, key⟩ := sample x hx hd
    obtain ⟨σ, hσ, h⟩ := hs y (mem_filter.mpr ⟨mem_univ _, hy⟩)
    refine ⟨σ, hσ, fun i r j s hir hjs => ?_⟩
    exact le_of_not_gt fun hbad => (h i r j s hir hjs).not_gt (key _ _ _ _ hbad)
  · rintro ⟨S, hS, hs⟩
    refine ⟨S, hS, fun y hy => ?_⟩
    have hmon := (mem_filter.mp hy).2
    have hval : Monotone (fun i => ((y i).val : ℝ)) := by
      intro i j hij
      exact Nat.cast_le.mpr (show (y i).val ≤ (y j).val from hmon hij)
    obtain ⟨σ, hσ, h⟩ := hs _ hval
    refine ⟨σ, hσ, fun i r j s hir hjs => ?_⟩
    have e := h i r j s hir hjs
    dsimp only at e ⊢
    exact_mod_cast e
