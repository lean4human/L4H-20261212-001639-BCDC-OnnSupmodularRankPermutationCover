import Target

section

open Matrix Finset
namespace Onn
variable {d : ℕ} {I : Type} [Fintype I]

/-- Choose a square nonsingular submatrix from rows separating points. -/
theorem extract_rows (a : I → Fin d → ℝ)
    (sep : ∀ v, (∀ i, a i ⬝ᵥ v = 0) → v = 0) :
    ∃ f : Fin d → I, (Matrix.of (fun i => a (f i))).det ≠ 0 := by
  classical
  let M : Matrix I (Fin d) ℝ := Matrix.of a
  have inj : Function.Injective M.mulVec := by
    intro v w h
    apply sub_eq_zero.mp
    apply sep
    intro i
    change (M *ᵥ (v - w)) i = 0
    rw [Matrix.mulVec_sub, h, sub_self]
    rfl
  have li : LinearIndependent ℝ Mᵀ.row := by
    rw [row_transpose]
    exact Matrix.mulVec_injective_iff.mp inj
  have hr : M.rank = d := by
    rw [← Matrix.rank_transpose, li.rank_matrix, Fintype.card_fin]
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℝ (Set.range M.row)
  let : Fintype b := ((Set.finite_range M.row).subset hb).fintype
  have hc : Fintype.card b = d := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank,
      Subtype.range_coe, hspan, ← Matrix.rank_eq_finrank_span_row, hr]
  let e := (Fintype.equivFinOfCardEq hc).symm
  choose f hf using fun i => hb (e i).property
  refine ⟨f, ?_⟩
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit]
  have heq : (Matrix.of fun i => a (f i)).row = Subtype.val ∘ e := by
    funext i
    exact hf i
  rw [heq]
  exact hli.comp e e.injective

/-- Maximality among the finite sets of tight inequalities suffices. -/
theorem vertex (a : I → Fin d → ℝ) (b : I → ℝ)
    (sep : ∀ v, (∀ i, a i ⬝ᵥ v = 0) → v = 0)
    (feas : ∃ x, ∀ i, b i ≤ a i ⬝ᵥ x) :
    ∃ x, (∀ i, b i ≤ a i ⬝ᵥ x) ∧ ∃ f : Fin d → I,
      (∀ j, a (f j) ⬝ᵥ x = b (f j)) ∧ (Matrix.of (fun i => a (f i))).det ≠ 0 := by
  classical
  let active (x : Fin d → ℝ) := univ.filter fun i => a i ⬝ᵥ x = b i
  let possible := (univ : Finset (Finset I)).filter fun S =>
    ∃ x, (∀ i, b i ≤ a i ⬝ᵥ x) ∧ active x = S
  obtain ⟨z, hz⟩ := feas
  obtain ⟨S, hS, hmax⟩ := possible.exists_max_image Finset.card
    ⟨active z, mem_filter.mpr ⟨mem_univ _, z, hz, rfl⟩⟩
  obtain ⟨x, hx, rfl⟩ := (mem_filter.mp hS).2
  have stop (v : Fin d → ℝ) (hv : ∀ i ∈ active x, a i ⬝ᵥ v = 0) (j : I) :
      a j ⬝ᵥ v ≤ 0 := by
    by_contra! hp
    let candidates := univ.filter fun i => 0 < a i ⬝ᵥ v
    let ratio (i : I) := (a i ⬝ᵥ x - b i) / (a i ⬝ᵥ v)
    obtain ⟨k, hk, hkmin⟩ := candidates.exists_min_image ratio
      ⟨j, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
    have hkpos := (mem_filter.mp hk).2
    have ht : 0 ≤ ratio k := div_nonneg (sub_nonneg.mpr (hx k)) hkpos.le
    let y := x - ratio k • v
    have hy (i : I) : b i ≤ a i ⬝ᵥ y := by
      dsimp only [y]
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      by_cases h : 0 < a i ⬝ᵥ v
      · have hl := (le_div_iff₀ h).mp (hkmin i (mem_filter.mpr ⟨mem_univ _, h⟩))
        linarith
      · have hneg := mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt h)
        linarith [hx i]
    have hsub : active x ⊂ active y := by
      constructor
      · intro i hi
        apply mem_filter.mpr
        refine ⟨mem_univ _, ?_⟩
        dsimp only [y]
        rw [dotProduct_sub, dotProduct_smul, hv i hi, smul_zero, sub_zero]
        exact (mem_filter.mp hi).2
      · intro rev
        apply hkpos.ne'
        apply hv k
        apply rev
        apply mem_filter.mpr
        refine ⟨mem_univ _, ?_⟩
        dsimp only [y, ratio]
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hkpos.ne']
        ring
    exact (card_lt_card hsub).not_ge
      (hmax (active y) (mem_filter.mpr ⟨mem_univ _, y, hy, rfl⟩))
  have full (v : Fin d → ℝ) (hv : ∀ i : ↥(active x), a i.val ⬝ᵥ v = 0) : v = 0 := by
    apply sep
    intro i
    refine le_antisymm (stop v (fun j h => hv ⟨j,h⟩) i) ?_
    have hn := stop (-v) (fun j h => by rw [dotProduct_neg, hv ⟨j,h⟩, neg_zero]) i
    rwa [dotProduct_neg, neg_nonpos] at hn
  obtain ⟨g, hg⟩ := extract_rows (fun i : ↥(active x) => a i.val) full
  exact ⟨x, hx, fun j => (g j).val, fun j => (mem_filter.mp (g j).property).2, hg⟩

end Onn
end

section

open Finset Matrix
namespace Onn
variable {d : ℕ}

noncomputable def rowR (a : Fin d → ℤ) : Fin d → ℝ := fun i => a i

def bound (d : ℕ) := 2 ^ d * d.factorial

/-- Cramer's rule with an explicit bound for the integer numerators. -/
theorem numerators (A : Matrix (Fin d) (Fin d) ℤ) (b : Fin d → ℤ)
    (ha : ∀ i j, |A i j| ≤ 2) (hb : ∀ i, |b i| ≤ 2)
    (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i)
    (eq : (A.map (Int.castRingHom ℝ)) *ᵥ x = rowR b)
    (nz : (A.map (Int.castRingHom ℝ)).det ≠ 0) :
    ∃ (t : ℝ) (y : Fin d → Fin (bound d + 1)), 0 < t ∧
      (fun i => ((y i).val : ℝ)) = t • x := by
  let φ := Int.castRingHom ℝ
  let C (i : Fin d) := A.updateCol i b
  have bd (i : Fin d) : (C i).det.natAbs ≤ bound d := by
    have he (k j : Fin d) : AbsoluteValue.abs (C i k j) ≤ (2 : ℤ) := by
      change |A.updateCol i b k j| ≤ 2
      rw [Matrix.updateCol_apply]
      split
      · apply hb
      · apply ha
    have hd := Matrix.det_le he
    change |(C i).det| ≤ _ at hd
    rw [Fintype.card_fin, nsmul_eq_mul, mul_comm] at hd
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
    simpa [bound] using hd
  have hcr : cramer (A.map φ) (rowR b) = (A.map φ).det • x := by
    rw [← eq, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
        Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  refine ⟨|(A.map φ).det|, fun i => ⟨(C i).det.natAbs, Nat.lt_succ_of_le (bd i)⟩,
    abs_pos.mpr nz, ?_⟩
  funext i
  change ((C i).det.natAbs : ℝ) = |(A.map φ).det| * x i
  have hdi : φ (C i).det = (A.map φ).det * x i := by
    rw [RingHom.map_det]
    change ((A.updateCol i b).map φ).det = _
    rw [Matrix.map_updateCol, ← Matrix.cramer_apply]
    exact congrFun hcr i
  rw [Nat.cast_natAbs, Int.cast_abs]
  change |φ (C i).det| = _
  rw [hdi, abs_mul, abs_of_nonneg (hx i)]

theorem small_point {I : Type} [Fintype I] (a : I → Fin d → ℤ) (b : I → ℤ)
    (ha : ∀ i j, |a i j| ≤ 2) (hb : ∀ i, |b i| ≤ 2)
    (coord : ∀ j, ∃ i, (∀ x, rowR (a i) ⬝ᵥ x = x j) ∧ b i = 0)
    (feas : ∃ x, ∀ i, (b i : ℝ) ≤ rowR (a i) ⬝ᵥ x) :
    ∃ (t : ℝ) (y : Fin d → Fin (bound d + 1)), 0 < t ∧
      ∀ i, t * (b i : ℝ) ≤ rowR (a i) ⬝ᵥ (fun j => ((y j).val : ℝ)) := by
  have sep (v : Fin d → ℝ) (hv : ∀ i, rowR (a i) ⬝ᵥ v = 0) : v = 0 := by
    funext j
    obtain ⟨i, hi, -⟩ := coord j
    exact (hi v).symm.trans (hv i)
  obtain ⟨x, hx, f, hf, hn⟩ := vertex (fun i => rowR (a i)) (fun i => (b i : ℝ)) sep feas
  have pos (j : Fin d) : 0 ≤ x j := by
    obtain ⟨i, hi, hb0⟩ := coord j
    simpa only [hi, hb0, Int.cast_zero] using hx i
  let M := Matrix.of (fun j => a (f j))
  obtain ⟨t, y, ht, hy⟩ := numerators M (fun j => b (f j)) (fun j => ha (f j))
    (fun j => hb (f j)) x pos (funext hf) hn
  refine ⟨t, y, ht, fun i => ?_⟩
  rw [hy, dotProduct_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hx i) ht.le

end Onn
end

section

open Finset Matrix
namespace Onn
variable {d : ℕ}

theorem scale_all {I : Type} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ t : ℝ, ∀ i, (if 0 < w i then (1 : ℝ) else 0) ≤ t * w i := by
  let S := univ.filter (fun i => 0 < w i)
  by_cases hs : S.Nonempty
  · obtain ⟨j, hj, hm⟩ := S.exists_min_image w hs
    have hp := (mem_filter.mp hj).2
    refine ⟨(w j)⁻¹, fun i => ?_⟩
    split
    next h =>
      have hmin := hm i (mem_filter.mpr ⟨mem_univ _, h⟩)
      exact (inv_mul_cancel₀ hp.ne').symm.le.trans (mul_le_mul_of_nonneg_left hmin (inv_nonneg.mpr hp.le))
    next => exact mul_nonneg (inv_nonneg.mpr hp.le) (hw i)
  · refine ⟨0, fun i => ?_⟩
    rw [ite_eq_right (fun h => hs ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩), zero_mul]

def entry (i j : Fin d) : ℤ := if j = i then 1 else 0

def rect (i j k l : Fin d) := entry i + entry j - entry k - entry l

theorem eval_entry (i : Fin d) (x : Fin d → ℝ) :
    rowR (entry i) ⬝ᵥ x = x i := by
  simp [rowR, entry, dotProduct]

theorem eval_rect (i j k l : Fin d) (x : Fin d → ℝ) :
    rowR (rect i j k l) ⬝ᵥ x = x i + x j - x k - x l := by
  have hr : rowR (rect i j k l) =
      rowR (entry i) + rowR (entry j) - rowR (entry k) - rowR (entry l) := by
    ext
    simp [rect, rowR]
  rw [hr, sub_dotProduct, sub_dotProduct, add_dotProduct]
  simp only [eval_entry]

theorem rect_bound (i j k l p : Fin d) : |rect i j k l p| ≤ 2 := by
  have h (q : Fin d) : 0 ≤ entry q p ∧ entry q p ≤ 1 := by
    unfold entry
    split <;> simp
  have := h i
  have := h j
  have := h k
  have := h l
  simp only [rect, Pi.sub_apply, Pi.add_apply, abs_le]
  omega

/-- Preserve every strict comparison of two sums, including repeated indices.
    The coordinates are shifted before the polyhedral reduction. -/
theorem sample (x : Fin d → ℝ) (hx : Monotone x) (hd : 0 < d) :
    ∃ y : Fin d → Fin (bound d + 1), Monotone y ∧
      ∀ i j k l, x k + x l < x i + x j →
        (y k).val + (y l).val < (y i).val + (y j).val := by
  classical
  let z := fun i => x i - x ⟨0,hd⟩
  have hz (i : Fin d) : 0 ≤ z i := sub_nonneg.mpr (hx (show (⟨0,hd⟩ : Fin d) ≤ i from Nat.zero_le _))
  let R := {q : Fin d × Fin d × Fin d × Fin d //
    x q.2.2.1 + x q.2.2.2 ≤ x q.1 + x q.2.1}
  let I := Fin d ⊕ R
  let a : I → Fin d → ℤ := Sum.elim entry
    (fun q => rect q.val.1 q.val.2.1 q.val.2.2.1 q.val.2.2.2)
  let w := fun q => rowR (a q) ⬝ᵥ z
  have hrect (q : R) : w (.inr q) =
      x q.val.1 + x q.val.2.1 - x q.val.2.2.1 - x q.val.2.2.2 := by
    simp only [w, a, Sum.elim_inr, eval_rect, z]
    ring
  have hw (q : I) : 0 ≤ w q := by
    cases q with
    | inl j => simpa only [w, a, Sum.elim_inl, eval_entry] using hz j
    | inr r => rw [hrect]; linarith [r.property]
  let b : I → ℤ := Sum.elim (fun _ => 0) (fun q => if 0 < w (.inr q) then 1 else 0)
  have ha (q : I) (p : Fin d) : |a q p| ≤ 2 := by
    cases q with
    | inl j => simp only [a, Sum.elim_inl, entry]; split <;> norm_num
    | inr r => apply rect_bound
  have hb (q : I) : |b q| ≤ 2 := by
    cases q <;> simp only [b, Sum.elim_inl, Sum.elim_inr]
    · norm_num
    · split <;> norm_num
  have feas : ∃ u, ∀ q, (b q : ℝ) ≤ rowR (a q) ⬝ᵥ u := by
    obtain ⟨s, hs⟩ := scale_all w hw
    refine ⟨s • z, fun q => ?_⟩
    rw [dotProduct_smul, smul_eq_mul]
    apply le_trans _ (hs q)
    cases q with
    | inl j => simp only [b, Sum.elim_inl, Int.cast_zero]; split <;> norm_num
    | inr r => simp [b]
  obtain ⟨t, y, ht, hy⟩ := small_point a b ha hb
    (fun j => ⟨.inl j, eval_entry j, rfl⟩) feas
  have key (i j k l : Fin d) (h : x k + x l ≤ x i + x j) :
      (if x k + x l < x i + x j then t else 0) ≤
        (y i).val + ((y j).val : ℝ) - (y k).val - (y l).val := by
    let q : R := ⟨(i,j,k,l), h⟩
    have e := hy (.inr q)
    have hwq : 0 < w (.inr q) ↔ x k + x l < x i + x j := by
      rw [hrect]
      dsimp only [q]
      constructor <;> intro <;> linarith
    simp only [b, Sum.elim_inr, hwq, a, eval_rect] at e
    split <;> rename_i hc <;> simpa [hc, q] using e
  refine ⟨y, ?_, ?_⟩
  · intro i j hij
    have e := key j j i j (by linarith [hx hij])
    change (y i).val ≤ (y j).val
    suffices ((y i).val : ℝ) ≤ (y j).val by exact_mod_cast this
    split at e <;> linarith
  · intro i j k l h
    have e := key i j k l h.le
    rw [ite_eq_left h] at e
    suffices ((y k).val : ℝ) + (y l).val < (y i).val + (y j).val by exact_mod_cast this
    linarith

end Onn
end

section

open Finset
open scoped Classical

namespace Onn
variable {X A : Type} [Fintype A] (G : Finset X) (R : X → A → Prop)

def covers (S : Finset A) := ∀ x ∈ G, ∃ a ∈ S, R x a

noncomputable def avoid (T : Finset X) : Finset A :=
  univ.filter fun a => ∀ x ∈ T, ¬ R x a

noncomputable def count (k : ℕ) : ℤ :=
  ∑ T ∈ G.powerset, (-1 : ℤ)^T.card * (((avoid R T).card.choose k : ℕ) : ℤ)

theorem choose_sum (T : Finset X) (k : ℕ) :
    (-1 : ℤ)^T.card * (((avoid R T).card.choose k : ℕ) : ℤ) =
      ∑ S ∈ univ.powersetCard k, if S ⊆ avoid R T then (-1 : ℤ)^T.card else 0 := by
  have e : ((univ : Finset A).powersetCard k).filter (fun S => S ⊆ avoid R T) =
      (avoid R T).powersetCard k := by
    ext s
    simp [and_comm]
  rw [← sum_filter, e, sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]

theorem one_family (S : Finset A) :
    (∑ T ∈ G.powerset, if S ⊆ avoid R T then (-1 : ℤ)^T.card else 0) =
      if covers G R S then 1 else 0 := by
  let U := G.filter fun x => ∀ a ∈ S, ¬ R x a
  have e : G.powerset.filter (fun T => S ⊆ avoid R T) = U.powerset := by
    ext T
    rw [mem_filter, mem_powerset, mem_powerset]
    constructor
    · rintro ⟨hTG, hA⟩ x hx
      exact mem_filter.mpr ⟨hTG hx, fun a ha => (mem_filter.mp (hA ha)).2 x hx⟩
    · intro h
      exact ⟨fun _ hx => (mem_filter.mp (h hx)).1,
        fun a ha => mem_filter.mpr ⟨mem_univ _, fun x hx => (mem_filter.mp (h hx)).2 a ha⟩⟩
  have emp : U = ∅ ↔ covers G R S := by
    simp [U, filter_eq_empty_iff, covers]
  rw [← sum_filter, e, sum_powerset_neg_one_pow_card]
  simp only [emp]

theorem inclusion (k : ℕ) :
    count G R k = (((univ.powersetCard k).filter (covers G R)).card : ℤ) := by
  unfold count
  simp_rw [choose_sum]
  rw [sum_comm]
  simp_rw [one_family]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem nonzero (k : ℕ) :
    count G R k ≠ 0 ↔ ∃ S : Finset A, S.card = k ∧ covers G R S := by
  rw [inclusion, Ne, Nat.cast_eq_zero]
  change _ ≠ (0 : ℕ) ↔ _
  rw [← Nat.pos_iff_ne_zero, card_pos]
  simp [Finset.Nonempty]

theorem threshold (N : ℕ) (hN : N = Fintype.card A) (k : ℕ) :
    (if count G R N = 0 then ⊤ else
      (((range N).filter fun j => count G R j = 0).card : WithTop ℕ)) ≤ (k : WithTop ℕ) ↔
    ∃ S : Finset A, S.card ≤ k ∧ covers G R S := by
  let Z := (range N).filter fun j => count G R j = 0
  constructor
  · intro h
    by_contra no
    have zero (j : ℕ) (hj : j ≤ k) : count G R j = 0 := by
      by_contra hne
      obtain ⟨S, hS, hcov⟩ := (nonzero G R j).mp hne
      exact no ⟨S, hS.le.trans hj, hcov⟩
    split at h
    next => exact WithTop.coe_ne_top (top_unique h)
    next hne =>
      have hk : k < N := lt_of_not_ge (fun hnk => hne (zero N hnk))
      have hle : Z.card ≤ k := WithTop.coe_le_coe.mp h
      have hsub : range (k+1) ⊆ Z := by
        intro j hj
        have hjk := Nat.le_of_lt_succ (mem_range.mp hj)
        exact mem_filter.mpr ⟨mem_range.mpr (hjk.trans_lt hk), zero j hjk⟩
      have := (card_le_card hsub).trans hle
      rw [card_range] at this
      omega
  · rintro ⟨S, hS, hcov⟩
    have nz (j : ℕ) (hj : S.card ≤ j) (hjN : j ≤ N) : count G R j ≠ 0 := by
      obtain ⟨T, hST, -, hT⟩ := exists_subsuperset_card_eq (subset_univ S) hj
        (by simpa only [card_univ, hN] using hjN)
      apply (nonzero G R j).mpr
      refine ⟨T, hT, fun x hx => ?_⟩
      obtain ⟨a, ha, e⟩ := hcov x hx
      exact ⟨a, hST ha, e⟩
    have hSN : S.card ≤ N := hN.symm ▸ card_le_univ S
    rw [ite_eq_right (nz N hSN le_rfl)]
    apply WithTop.coe_le_coe.mpr
    have sub : Z ⊆ range k := by
      intro j hj
      obtain ⟨hjN, hz⟩ := mem_filter.mp hj
      exact mem_range.mpr (lt_of_not_ge fun hkj =>
        nz j (hS.trans hkj) (mem_range.mp hjN).le hz)
    exact (card_le_card sub).trans (card_range k).le

end Onn
end
