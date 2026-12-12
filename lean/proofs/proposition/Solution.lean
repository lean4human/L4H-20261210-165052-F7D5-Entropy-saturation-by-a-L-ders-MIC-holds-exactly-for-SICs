import Target

open Matrix MeasureTheory
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

abbrev QVec (d : ℕ) := EuclideanSpace ℂ (Fin d)

variable {d : ℕ}

-- Work with outer products of Euclidean vectors, including unnormalized vectors.
noncomputable def qR (v : QVec d) : Mat d := vecMulVec v.ofLp (star v.ofLp)

lemma qR_mul (v w : QVec d) :
    qR v * qR w = ⟪v, w⟫_ℂ • vecMulVec v.ofLp (star w.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, qR, qR, vecMulVec_mul_vecMulVec,
    vecMulVec_smul, dotProduct_comm]

lemma qR_trace (v : QVec d) : trace (qR v) = (‖v‖ : ℂ) ^ 2 := by
  rw [qR, trace_vecMulVec, ← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K]
  simp

lemma qR_pair (v w : QVec d) : trace (qR v * qR w) = (↑(‖⟪v, w⟫_ℂ‖ ^ 2) : ℂ) := by
  rw [qR_mul, trace_smul, trace_vecMulVec,
    ← EuclideanSpace.inner_eq_star_dotProduct, ← inner_conj_symm w v, smul_eq_mul,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma qR_sand (v : QVec d) (X : Mat d) :
    qR v * X * qR v = trace (qR v * X) • qR v := by
  rw [qR, vecMulVec_mul, vecMulVec_mul_vecMulVec, trace_vecMulVec,
    dotProduct_comm, vecMulVec_smul]

lemma qR_sq {v : QVec d} (hv : ‖v‖ = 1) : qR v * qR v = qR v := by
  simpa [inner_self_eq_norm_sq_to_K, hv, qR] using qR_mul v v

lemma qHfun {A : Mat d} (h : A.IsHermitian) (f : ℝ → ℝ) :
    hfun f A = ∑ i, (f (h.eigenvalues i) : ℂ) • qR (h.eigenvectorBasis i) := by
  rw [hfun, dite_eq_left h, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  ext j k
  rw [mul_apply]
  simp [Matrix.sum_apply, qR, mul_diagonal, vecMulVec_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma qBlocks {A : Mat d} (h : A.IsHermitian) :
    ∑ i, qR (h.eigenvectorBasis i) = 1 := by
  have he := qHfun h (fun _ => 1)
  rw [hfun, dite_eq_left h, ← h.cfc_eq, cfc_const (ha := h.isSelfAdjoint)] at he
  simpa using he.symm

lemma qSpec {A : Mat d} (h : A.IsHermitian) :
    A = ∑ i, (h.eigenvalues i : ℂ) • qR (h.eigenvectorBasis i) := by
  have he := qHfun h id
  rw [hfun, dite_eq_left h, ← h.cfc_eq, cfc_id ℝ A h.isSelfAdjoint] at he
  exact he

lemma qTr {A : Mat d} (h : A.IsHermitian) :
    (trace A).re = ∑ i, h.eigenvalues i := by
  simp [h.trace_eq_sum_eigenvalues, Complex.re_sum]

lemma qAct {A : Mat d} (h : A.IsHermitian) (i : Fin d) :
    A * qR (h.eigenvectorBasis i) =
      (h.eigenvalues i : ℂ) • qR (h.eigenvectorBasis i) := by
  rw [qR, mul_vecMulVec, h.mulVec_eigenvectorBasis, RCLike.real_smul_eq_coe_smul (K := ℂ),
    smul_vecMulVec]
  rfl

lemma qLeft {A : Mat d} (h : A.IsHermitian) (i : Fin d) :
    qR (h.eigenvectorBasis i) * A = (h.eigenvalues i : ℂ) • qR (h.eigenvectorBasis i) := by
  have he := congrArg Matrix.conjTranspose (qAct h i)
  simpa [qR, h.eq] using he

lemma qFuncAct {A X : Mat d} (h : A.IsHermitian) {r : ℝ} (hx : A * X = (r : ℂ) • X)
    (f : ℝ → ℝ) : hfun f A * X = (f r : ℂ) • X := by
  have H (i : Fin d) : (f (h.eigenvalues i) : ℂ) • (qR (h.eigenvectorBasis i) * X) =
      (f r : ℂ) • (qR (h.eigenvectorBasis i) * X) := by
    by_cases he : h.eigenvalues i = r
    · rw [he]
    have e := congrArg (fun Y : Mat d => qR (h.eigenvectorBasis i) * Y) hx
    rw [← mul_assoc, qLeft, smul_mul_assoc, mul_smul_comm, ← sub_eq_zero,
      ← sub_smul, smul_eq_zero] at e
    rw [e.resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne he)), smul_zero, smul_zero]
  rw [qHfun h, Finset.sum_mul]
  simp_rw [smul_mul_assoc, H]
  rw [← Finset.smul_sum, ← Finset.sum_mul, qBlocks, one_mul]

lemma qXLog {A : Mat d} (h : A.IsHermitian) :
    A * hfun Real.log A = ∑ i, ((h.eigenvalues i * Real.log (h.eigenvalues i) : ℝ) : ℂ) •
      qR (h.eigenvectorBasis i) := by
  rw [qHfun h, Finset.mul_sum]
  simp_rw [mul_smul_comm, qAct, smul_smul, Complex.ofReal_mul, mul_comm (↑(Real.log _) : ℂ)]

lemma qEntropy {A : Mat d} (h : A.IsHermitian) :
    vnEntropy A = -(trace (A * hfun Real.log A)).re := by
  rw [vnEntropy, dite_eq_left h, qXLog h, trace_sum, Complex.re_sum]
  simp [trace_smul, qR_trace, h.eigenvectorBasis.orthonormal.1, Real.negMulLog, Finset.sum_neg_distrib]

-- The scalar logarithm gap is strict off the diagonal, even at r = 0.
noncomputable def qGap (r s : ℝ) := r * Real.log r - r * Real.log s - r + s

lemma qGap_pos {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) (hne : r ≠ s) : 0 < qGap r s := by
  rcases hr.eq_or_lt with he | hp
  · simp [qGap, ← he, hs]
  have ht := Real.log_lt_sub_one_of_pos (div_pos hs hp) (div_ne_one_of_ne hne.symm)
  rw [Real.log_div hs.ne' hp.ne'] at ht
  have hm := mul_lt_mul_of_pos_left ht hp
  rw [mul_sub r (s / r), mul_div_cancel₀ _ hp.ne'] at hm
  unfold qGap
  linarith

lemma qGap_nn {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) : 0 ≤ qGap r s := by
  by_cases e : r = s
  · simp [e, qGap]
  exact (qGap_pos hr hs e).le

noncomputable def qW (u v : QVec d) (r s : ℝ) := qGap r s * ‖⟪u, v⟫_ℂ‖ ^ 2

lemma qW_eq {u v : QVec d} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s)
    (hw : qW u v r s = 0) :
    (r : ℂ) • (qR u * qR v) = (s : ℂ) • (qR u * qR v) := by
  by_cases he : r = s
  · rw [he]
  have hz := (mul_eq_zero.mp hw).resolve_left (qGap_pos hr hs he).ne'
  have : ⟪u, v⟫_ℂ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  simp [qR_mul, this]

-- Resolve the two sides of a matrix product in the two spectral bases.
noncomputable def qMix {A B : Mat d} (h : A.IsHermitian) (g : B.IsHermitian)
    (f : ℝ → ℝ → ℝ) : Mat d :=
  ∑ i, ∑ j, (f (h.eigenvalues i) (g.eigenvalues j) : ℂ) •
    (qR (h.eigenvectorBasis i) * qR (g.eigenvectorBasis j))

lemma qMixL {A B : Mat d} (h : A.IsHermitian) (g : B.IsHermitian) (f : ℝ → ℝ) :
    qMix h g (fun r _ => f r) =
      ∑ i, (f (h.eigenvalues i) : ℂ) • qR (h.eigenvectorBasis i) := by
  unfold qMix
  simp_rw [← Finset.smul_sum, ← Finset.mul_sum, qBlocks, mul_one]

lemma qMixR {A B : Mat d} (h : A.IsHermitian) (g : B.IsHermitian) :
    qMix h g (fun _ s => s) = B := by
  unfold qMix
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum, ← Finset.sum_mul, qBlocks, one_mul]
  exact (qSpec g).symm

lemma qMixCross {A B : Mat d} (h : A.IsHermitian) (g : B.IsHermitian) :
    qMix h g (fun r s => r * Real.log s) = A * hfun Real.log B := by
  conv_rhs => rw [qSpec h, qHfun g]
  unfold qMix
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.ofReal_mul, mul_comm (↑(Real.log _) : ℂ)]

lemma qMixGap {A B : Mat d} (h : A.IsHermitian) (g : B.IsHermitian) :
    qMix h g qGap = A * (hfun Real.log A - hfun Real.log B) - A + B := by
  have he : qMix h g (fun r _ => r) = A := (qMixL h g id).trans (qSpec h).symm
  rw [mul_sub, ← qMixCross h g, qXLog h, ← qMixL h g (fun r => r * Real.log r)]
  conv_rhs => rhs; rw [← qMixR h g]
  conv_rhs => lhs; rhs; rw [← he]
  simp only [qMix, qGap, Complex.ofReal_add, Complex.ofReal_sub, add_smul,
    sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib]

lemma qKlein {A B : Mat d} (ha : A.PosSemidef) (g : B.IsHermitian)
    (hb : ∀ j, 0 < g.eigenvalues j) (ht : trace A = trace B) :
    0 ≤ relEnt A B ∧ (relEnt A B = 0 → A = B) := by
  let h := ha.isHermitian
  let w := fun i j => qW (h.eigenvectorBasis i) (g.eigenvectorBasis j)
    (h.eigenvalues i) (g.eigenvalues j)
  have hn (i j) : 0 ≤ w i j :=
    mul_nonneg (qGap_nn (ha.eigenvalues_nonneg i) (hb j)) (sq_nonneg _)
  have he : relEnt A B = ∑ i, ∑ j, w i j := by
    have ht' : relEnt A B = (trace (qMix h g qGap)).re := by
      rw [qMixGap, trace_add, trace_sub, ht, sub_add_cancel, relEnt]
    rw [ht']
    simp only [qMix, trace_sum, Complex.re_sum, trace_smul, qR_pair, smul_eq_mul,
      ← Complex.ofReal_mul, Complex.ofReal_re, w, qW]
  rw [he]
  have hN (i) (_ : i ∈ Finset.univ) := Finset.sum_nonneg (s := Finset.univ)
    (fun j _ => hn i j)
  refine ⟨Finset.sum_nonneg hN, fun hz => ?_⟩
  have hz' (i j) : w i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hn i k)).mp
      ((Finset.sum_eq_zero_iff_of_nonneg hN).mp hz i (Finset.mem_univ _)) j (Finset.mem_univ _)
  calc
    A = qMix h g (fun r _ => r) := (qSpec h).trans (qMixL h g id).symm
    _ = qMix h g (fun _ s => s) := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        qW_eq (ha.eigenvalues_nonneg i) (hb j) (hz' i j)
    _ = B := qMixR h g

open scoped MatrixOrder

lemma qRoot {A : Mat d} (h : A.PosSemidef) : hfun Real.sqrt A = CFC.sqrt A := by
  rw [hfun, dite_eq_left h.isHermitian, CFC.sqrt_eq_real_sqrt A h.nonneg,
    cfcₙ_eq_cfc, h.isHermitian.cfc_eq]

lemma qRootPos {A : Mat d} (h : A.PosSemidef) : (hfun Real.sqrt A).PosSemidef := by
  rw [qRoot h]
  exact (CFC.sqrt_nonneg A).posSemidef

lemma qRootSq {A : Mat d} (h : A.PosSemidef) : hfun Real.sqrt A * hfun Real.sqrt A = A := by
  rw [qRoot h, CFC.sqrt_mul_sqrt_self A h.nonneg]

variable {E : Fin (d ^ 2) → Mat d}

lemma qChTrace (h : isMIC E) (X : Mat d) : trace (luders E X) = trace X := by
  have he (i) : trace (hfun Real.sqrt (E i) * X * hfun Real.sqrt (E i)) =
      trace (E i * X) := by
    rw [trace_mul_comm, ← mul_assoc, qRootSq (h.1 i)]
  rw [luders, trace_sum]
  simp_rw [he]
  rw [← trace_sum, ← Finset.sum_mul, h.2.2, one_mul]

lemma qChPos (h : isMIC E) {X : Mat d} (hx : X.PosSemidef) : (luders E X).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  refine Finset.sum_nonneg fun i _ => ?_
  have g := hx.mul_mul_conjTranspose_same (hfun Real.sqrt (E i))
  rw [(qRootPos (h.1 i)).isHermitian.eq] at g
  exact g.nonneg

lemma qRpos (v : QVec d) : (qR v).PosSemidef := posSemidef_vecMulVec_self_star _

lemma qSigPos {P : Mat d} (hp : P.PosSemidef) : (sigmaP P).PosDef := by
  have ht : (0 : ℂ) < 1 / ((d : ℂ) + 1) := by
    simpa using (Complex.zero_lt_real.mpr (show (0 : ℝ) < 1 / ((d : ℝ) + 1) by positivity))
  exact (Matrix.PosDef.one.add_posSemidef hp).smul ht

lemma qSigTrace {P : Mat d} (ht : trace P = 1) : trace (sigmaP P) = 1 := by
  have hn : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (show d + 1 ≠ 0 by omega)
  rw [sigmaP, trace_smul, trace_add, ht, trace_one, Fintype.card_fin, smul_eq_mul,
    div_mul_cancel₀ _ hn]

-- Compute the logarithm on the ranges of P and 1 - P separately.
lemma qSigLog {P : Mat d} (hp : P.PosSemidef) (he : P * P = P) :
    hfun Real.log (sigmaP P) =
      (Real.log 2 : ℂ) • P - (Real.log ((d : ℝ) + 1) : ℂ) • (1 : Mat d) := by
  have hs := (qSigPos hp).isHermitian
  have a : sigmaP P * P = (↑(2 / ((d : ℝ) + 1) : ℝ) : ℂ) • P := by
    rw [sigmaP, smul_mul_assoc, add_mul, one_mul, he, ← two_smul ℂ P, smul_smul]
    push_cast
    ring_nf
  have b : sigmaP P * (1 - P) = (↑(1 / ((d : ℝ) + 1) : ℝ) : ℂ) • (1 - P) := by
    rw [sigmaP, smul_mul_assoc, add_mul, one_mul, mul_sub, mul_one, he, sub_self, add_zero]
    push_cast
    rfl
  have hn : (d : ℝ) + 1 ≠ 0 := by positivity
  calc
    _ = hfun Real.log (sigmaP P) * P + hfun Real.log (sigmaP P) * (1 - P) := by
      rw [← mul_add, add_sub_cancel, mul_one]
    _ = _ := by
      rw [qFuncAct hs a, qFuncAct hs b, Real.log_div (by norm_num) hn,
        Real.log_div one_ne_zero hn, Real.log_one]
      push_cast
      module

noncomputable def qF (E : Fin (d ^ 2) → Mat d) (P : Mat d) :=
  (trace (P * luders E P)).re

lemma qPoint (h : isMIC E) {P : Mat d} (hp : P.PosSemidef) (he : P * P = P)
    (ht : trace P = 1) :
    relEnt (luders E P) (sigmaP P) =
      Real.log ((d : ℝ) + 1) - vnEntropy (luders E P) - qF E P * Real.log 2 := by
  rw [qEntropy (qChPos h hp).isHermitian, relEnt, qSigLog hp he, mul_sub, mul_sub,
    mul_smul_comm, mul_smul_comm, mul_one, trace_sub, trace_sub, trace_smul, trace_smul,
    qChTrace h, ht, trace_mul_comm (luders E P) P, smul_eq_mul, smul_eq_mul, mul_one]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul, qF]
  ring

lemma qTrSq {A : Mat d} (h : A.IsHermitian) :
    (trace (A * A)).re = ∑ i, h.eigenvalues i ^ 2 := by
  conv_lhs => arg 1; arg 1; rhs; rw [qSpec h]
  simp_rw [Finset.mul_sum, mul_smul_comm, qAct, smul_smul, trace_sum, Complex.re_sum]
  simp [trace_smul, qR_trace, h.eigenvectorBasis.orthonormal.1, sq, ← Complex.ofReal_mul]

-- For a positive matrix the trace square dominates the sum of squared eigenvalues.
lemma qRankBound {A : Mat d} (h : A.PosSemidef) :
    (trace (A * A)).re ≤ (trace A).re ^ 2 := by
  rw [qTrSq h.1, qTr h.1, sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := h.1.eigenvalues) (fun j _ => h.eigenvalues_nonneg j)
        (Finset.mem_univ i)) (h.eigenvalues_nonneg i)

lemma qNonzeroEig {A : Mat d} (h : A.IsHermitian) (ha : A ≠ 0) :
    ∃ i, h.eigenvalues i ≠ 0 := by
  by_contra! hn
  apply ha
  conv_lhs => rw [qSpec h]
  simp [hn]

lemma qRankOne (v : QVec d) (hv : ‖v‖ = 1) : isRankOneProj (qR v) := by
  have hn : qR v ≠ 0 := by
    intro hz
    have h := qR_trace v
    simp [hz, hv] at h
  have h := (qRpos v).1
  obtain ⟨i, hi⟩ := qNonzeroEig h hn
  refine ⟨h, qR_sq hv, le_antisymm (rank_vecMulVec_le _ _) ?_⟩
  rw [h.rank_eq_card_non_zero_eigs]
  exact Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩

lemma qRankDecomp {P : Mat d} (h : isRankOneProj P) :
    ∃ v : QVec d, ‖v‖ = 1 ∧ P = qR v := by
  obtain ⟨g, he, hr⟩ := h
  rw [g.rank_eq_card_non_zero_eigs] at hr
  obtain ⟨⟨i, hi⟩, hu⟩ := Fintype.card_eq_one_iff.mp hr
  have hd : P = (g.eigenvalues i : ℂ) • qR (g.eigenvectorBasis i) := by
    conv_lhs => rw [qSpec g]
    refine Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)
    have hz : g.eigenvalues j = 0 := by
      by_contra hn
      exact hj (congrArg Subtype.val (hu ⟨j, hn⟩))
    simp [hz]
  have ht := g.eigenvectorBasis.orthonormal.1 i
  refine ⟨_, ht, ?_⟩
  rw [hd, smul_mul_assoc, mul_smul_comm, qR_sq ht] at he
  exact hd.trans ((smul_right_injective _ (Complex.ofReal_ne_zero.mpr hi)) he)

lemma qRankEq {A : Mat d} (h : A.PosSemidef) (hne : A ≠ 0)
    (he : (trace (A * A)).re = (trace A).re ^ 2) :
    ∃ v : QVec d, ‖v‖ = 1 ∧ A = (trace A).re • qR v := by
  let g := h.isHermitian
  obtain ⟨i, hi⟩ := qNonzeroEig g hne
  have hp := lt_of_le_of_ne (h.eigenvalues_nonneg i) (Ne.symm hi)
  have hh (j) (_ : j ∈ Finset.univ) : g.eigenvalues j ^ 2 ≤ (trace A).re * g.eigenvalues j := by
    rw [qTr g, sq]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := g.eigenvalues) (fun k _ => h.eigenvalues_nonneg k)
        (Finset.mem_univ j)) (h.eigenvalues_nonneg j)
  have ht : g.eigenvalues i = (trace A).re := by
    have he' : ∑ j, g.eigenvalues j ^ 2 = ∑ j, (trace A).re * g.eigenvalues j := by
      rw [← qTrSq g, ← Finset.mul_sum, ← qTr g, he, sq]
    have hx := (Finset.sum_eq_sum_iff_of_le hh).mp he' i (Finset.mem_univ _)
    rw [sq] at hx
    exact mul_right_cancel₀ hp.ne' hx
  refine ⟨_, g.eigenvectorBasis.orthonormal.1 i, ?_⟩
  conv_lhs => rw [qSpec g]
  rw [Finset.sum_eq_single i, ht, Complex.coe_smul]
  · intro j _ hji
    have hz : ∑ k ∈ Finset.univ.erase i, g.eigenvalues k = 0 := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), ← qTr g, ht, sub_self]
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => h.eigenvalues_nonneg k)).mp hz j (by simp [hji])
    simp [show g.eigenvalues j = 0 from hj]
  · simp

open NormedSpace Metric Filter Topology

-- Transfer the given ball average to functions of normalized Euclidean vectors.
noncomputable def qU (d : ℕ) := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d => ℂ)

lemma qImage {s : Set (QVec d)} : qU d '' s = (qU d).symm ⁻¹' s := by
  ext x
  exact ⟨fun ⟨v, hv, hvx⟩ => by simp [← hvx, hv],
    fun hx => ⟨_, hx, (qU d).apply_symm_apply x⟩⟩

lemma qUnit (d : ℕ) : unitBall d = qU d '' closedBall 0 1 := by
  ext x
  let v := (qU d).symm x
  have hx : nsq x = ‖v‖ ^ 2 := (EuclideanSpace.norm_sq_eq v).symm
  rw [qImage]
  change nsq x ≤ 1 ↔ v ∈ closedBall (0 : QVec d) 1
  rw [hx, mem_closedBall, dist_zero_right]
  constructor <;> intro h <;> nlinarith [norm_nonneg v]

lemma qCompact (d : ℕ) : IsCompact (unitBall d) := by
  rw [qUnit]
  exact (isCompact_closedBall _ _).image (qU d).continuous

lemma qInterior (d : ℕ) {v : QVec d} (hv : ‖v‖ < 1) : unitBall d ∈ 𝓝 (qU d v) := by
  rw [qUnit, qImage]
  exact (qU d).symm.continuous.continuousAt.preimage_mem_nhds
    (closedBall_mem_nhds_of_mem (by simpa using hv))

lemma qVol (d : ℕ) : 0 < (volume (unitBall d)).toReal :=
  ENNReal.toReal_pos (volume.measure_pos_of_mem_nhds
    (qInterior (v := 0) d (by simp))).ne' (qCompact d).measure_lt_top.ne

noncomputable def qN (x : Fin d → ℂ) : QVec d := normalize ((qU d).symm x)

lemma qProject (x : Fin d → ℂ) : pureProj x = qR (qN x) := by
  let v := (qU d).symm x
  have hx : nsq x = ‖v‖ ^ 2 := (EuclideanSpace.norm_sq_eq v).symm
  rw [pureProj, hx]
  change _ = qR (‖v‖⁻¹ • v)
  rw [← Complex.ofReal_inv, Complex.coe_smul, qR, WithLp.ofLp_smul, star_smul, star_trivial (‖v‖⁻¹),
    smul_vecMulVec, vecMulVec_smul, smul_smul]
  simp [v, qU, sq]

noncomputable def qAvg (f : QVec d → ℝ) :=
  (∫ x in unitBall d, f (qN x)) / (volume (unitBall d)).toReal

lemma qHaar (f : Mat d → ℝ) : haarAvg d f = qAvg (fun v => f (qR v)) := by
  simp only [haarAvg, qAvg, qProject]

lemma qAE [NeZero d] : ∀ᵐ x ∂volume.restrict (unitBall d), ‖qN x‖ = 1 := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
  have he : ∀ᵐ x : Fin d → ℂ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_of_ae he] with x hx
  exact norm_normalize (by simpa using hx)

lemma qInt {f : QVec d → ℝ} (hf : Continuous f) :
    Integrable (fun x => f (qN x)) (volume.restrict (unitBall d)) := by
  let : IsFiniteMeasure (volume.restrict (unitBall d)) :=
    ⟨by simpa using (qCompact d).measure_lt_top⟩
  have hm : Measurable (@qN d) := by
    unfold qN NormedSpace.normalize
    exact ((qU d).symm.continuous.measurable.norm.inv).smul (qU d).symm.continuous.measurable
  obtain ⟨C, hc⟩ := (isCompact_closedBall (0 : QVec d) 1).exists_bound_of_continuousOn
    hf.continuousOn
  refine Integrable.of_bound ((hf.measurable.comp hm).aestronglyMeasurable) C
    (Eventually.of_forall fun x => hc (qN x) ?_)
  rw [mem_closedBall, dist_zero_right, qN]
  by_cases hz : (qU d).symm x = 0
  · simp [hz]
  · exact (norm_normalize hz).le

lemma qCong [NeZero d] {f g : QVec d → ℝ} (h : ∀ v, ‖v‖ = 1 → f v = g v) :
    qAvg f = qAvg g := by
  unfold qAvg
  exact congrArg (· / _) (integral_congr_ae (qAE.mono fun x hx => h _ hx))

lemma qConst (c : ℝ) : qAvg (fun _ : QVec d => c) = c := by
  rw [qAvg, setIntegral_const, smul_eq_mul, mul_comm]
  exact mul_div_cancel_right₀ c (qVol d).ne'

lemma qAdd {f g : QVec d → ℝ} (hf : Continuous f) (hg : Continuous g) :
    qAvg (fun v => f v + g v) = qAvg f + qAvg g := by
  unfold qAvg
  rw [integral_add (qInt hf) (qInt hg), add_div]

lemma qSub {f g : QVec d → ℝ} (hf : Continuous f) (hg : Continuous g) :
    qAvg (fun v => f v - g v) = qAvg f - qAvg g := by
  unfold qAvg
  rw [integral_sub (qInt hf) (qInt hg), sub_div]

lemma qScale (c : ℝ) (f : QVec d → ℝ) :
    qAvg (fun v => c * f v) = c * qAvg f := by
  unfold qAvg
  rw [integral_const_mul, mul_div_assoc]

lemma qSum {ι : Type} [Fintype ι] (f : ι → QVec d → ℝ) (hf : ∀ i, Continuous (f i)) :
    qAvg (fun v => ∑ i, f i v) = ∑ i, qAvg (f i) := by
  unfold qAvg
  rw [integral_finsetSum _ (fun i _ => qInt (hf i)), Finset.sum_div]

-- Test continuity at half the unit vector, strictly inside the integration ball.
lemma qAvg_zero [NeZero d] {f : QVec d → ℝ} (hf : Continuous f)
    (hn : ∀ v, ‖v‖ = 1 → 0 ≤ f v) :
    0 ≤ qAvg f ∧ (qAvg f = 0 → ∀ v, ‖v‖ = 1 → f v = 0) := by
  have hnn : 0 ≤ᵐ[volume.restrict (unitBall d)] (fun x => f (qN x)) :=
    qAE.mono fun _ hx => hn _ hx
  refine ⟨div_nonneg (integral_nonneg_of_ae hnn) (qVol d).le, fun hz v hv => ?_⟩
  have hI := (div_eq_zero_iff.mp hz).resolve_right (qVol d).ne'
  have ha := (integral_eq_zero_iff_of_nonneg_ae hnn (qInt hf)).mp hI
  let w := (1/2 : ℝ) • v
  let x := qU d w
  have hw : ‖w‖ = 1/2 := by simp [w, norm_smul, hv]
  have hx : (qU d).symm x = w := (qU d).symm_apply_apply _
  have hc : ContinuousAt (fun y => f (qN y)) x := by
    apply hf.continuousAt.comp
    exact (((qU d).symm.continuous.continuousAt.norm.inv₀
      (by rw [hx, hw]; norm_num)).smul (qU d).symm.continuous.continuousAt)
  have hy : qN x = v := by
    rw [qN, hx, show w = (1/2 : ℝ) • v from rfl, normalize_smul_of_pos (by norm_num : (0 : ℝ) < 1/2),
      normalize_eq_self_of_norm_eq_one hv]
  by_contra hne
  have ht := hc.eventually_ne (show f (qN x) ≠ 0 by rwa [hy])
  have hu := qInterior (v := w) d (by rw [hw]; norm_num)
  have hm := volume.measure_pos_of_mem_nhds (inter_mem hu ht)
  have hr := (ae_restrict_iff' (qCompact d).measurableSet).mp ha
  rw [ae_iff] at hr
  exact hm.ne' (measure_mono_null (fun y h => fun e => h.2 (e h.1)) hr)

-- A unitary preserves the ball, so uniqueness of Haar measure fixes its volume factor.
lemma qInv (U : QVec d ≃ₗᵢ[ℂ] QVec d) (f : QVec d → ℝ) :
    qAvg (fun v => f (U v)) = qAvg f := by
  let T := (qU d).symm.trans (U.toContinuousLinearEquiv.trans (qU d))
  have hT (x) : (qU d).symm (T x) = U ((qU d).symm x) := (qU d).symm_apply_apply _
  have ht : T ⁻¹' unitBall d = unitBall d := by
    rw [qUnit, qImage]
    ext x
    simp [Set.mem_preimage, hT]
  let K : TopologicalSpace.PositiveCompacts (Fin d → ℂ) :=
    ⟨⟨unitBall d, qCompact d⟩, ⟨_, mem_interior_iff_mem_nhds.mpr
      (qInterior (v := 0) d (by simp))⟩⟩
  have hi : MeasurePreserving T volume volume := by
    have := T.isAddHaarMeasure_map volume
    refine ⟨T.continuous.measurable, ?_⟩
    calc
      _ = (volume.map T) (unitBall d) • Measure.addHaarMeasure K :=
        Measure.addHaarMeasure_unique _ K
      _ = volume := by
        rw [Measure.map_apply T.continuous.measurable (qCompact d).measurableSet, ht]
        exact (Measure.addHaarMeasure_unique volume K).symm
  have he := hi.restrict_preimage (qCompact d).measurableSet
  rw [ht] at he
  have hn (x) : U (qN x) = qN (T x) := by
    unfold qN NormedSpace.normalize
    rw [hT, U.norm_map, ← Complex.coe_smul, U.map_smul, Complex.coe_smul]
  unfold qAvg
  simp_rw [hn]
  exact congrArg (· / _) (he.integral_comp T.toHomeomorph.measurableEmbedding (fun x => f (qN x)))

lemma qBasisAt [NeZero d] {v : QVec d} (hv : ‖v‖ = 1) :
    ∃ b : OrthonormalBasis (Fin d) ℂ (QVec d), b 0 = v := by
  let s : Set (Fin d) := {0}
  have ho : Orthonormal ℂ (s.domRestrict (fun _ => v)) := by
    refine ⟨fun _ => hv, fun i j hij => ?_⟩
    exact False.elim (hij (Subtype.ext ((show i.val = 0 from i.property).trans
      (show j.val = 0 from j.property).symm)))
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp [QVec])
  exact ⟨b, hb 0 rfl⟩

noncomputable def qFourth (u : QVec d) := qAvg (fun v => ‖⟪u, v⟫_ℂ‖ ^ 4)

lemma qRot [NeZero d] {u v : QVec d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    qFourth u = qFourth v := by
  obtain ⟨a, ha⟩ := qBasisAt hu
  obtain ⟨b, hb⟩ := qBasisAt hv
  let U := a.equiv b (Equiv.refl _)
  have he : U u = v := by rw [← ha, ← hb]; exact a.equiv_apply_basis b _ _
  unfold qFourth
  rw [← qInv U (fun x => ‖⟪v, x⟫_ℂ‖ ^ 4)]
  simp_rw [← he, U.inner_map_map]

lemma qFourth_eq [NeZero d] {u : QVec d} (hu : ‖u‖ = 1) (v : QVec d) :
    qFourth v = ‖v‖ ^ 4 * qFourth u := by
  by_cases hv : v = 0
  · simp [hv, qFourth, qConst]
  rw [← qRot (norm_normalize hv) hu]
  unfold qFourth
  rw [← qScale]
  apply congrArg qAvg
  funext w
  conv_lhs => rw [← norm_smul_normalize v]
  rw [← Complex.coe_smul, inner_smul_left]
  simp [mul_pow]

-- Four phases isolate the mixed moment of two orthogonal coordinates.
lemma qPolarScalar (a b : ℂ) :
    (‖a + b‖ ^ 4 + ‖a - b‖ ^ 4) +
      (‖a + (-Complex.I) * b‖ ^ 4 + ‖a - (-Complex.I) * b‖ ^ 4) =
      4 * ‖a‖ ^ 4 + 4 * ‖b‖ ^ 4 + 16 * (‖a‖ ^ 2 * ‖b‖ ^ 2) := by
  simp only [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.sq_norm,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    neg_mul, Complex.neg_re, Complex.neg_im, Complex.I_mul_re, Complex.I_mul_im]
  ring

lemma qPolar (u v : QVec d) :
    qFourth (u + v) + qFourth (u - v) +
      (qFourth (u + Complex.I • v) + qFourth (u - Complex.I • v)) =
      4 * qFourth u + 4 * qFourth v +
        16 * qAvg (fun x => ‖⟪u, x⟫_ℂ‖ ^ 2 * ‖⟪v, x⟫_ℂ‖ ^ 2) := by
  unfold qFourth
  simp only [← qScale]
  repeat rw [← qAdd (by fun_prop) (by fun_prop)]
  apply congrArg qAvg
  funext x
  simp only [inner_add_left, inner_sub_left, inner_smul_left, Complex.conj_I]
  exact qPolarScalar _ _

lemma qOrthFourth [NeZero d] {u v : QVec d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (he : ⟪u, v⟫_ℂ = 0) : qFourth (u + v) = 4 * qFourth u := by
  rw [qFourth_eq hu, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq ‖u + v‖,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ he, hu, hv]
  norm_num

lemma qOrthMix [NeZero d] {u v : QVec d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (he : ⟪u, v⟫_ℂ = 0) :
    qAvg (fun x => ‖⟪u, x⟫_ℂ‖ ^ 2 * ‖⟪v, x⟫_ℂ‖ ^ 2) = qFourth u / 2 := by
  have h := qPolar u v
  have ht : ‖Complex.I • v‖ = 1 := by simp [norm_smul, hv]
  rw [sub_eq_add_neg, sub_eq_add_neg, qOrthFourth hu hv he,
    qOrthFourth hu (by simpa using hv : ‖-v‖ = 1) (by simp [he]),
    qOrthFourth hu ht (by simp [he]),
    qOrthFourth hu (by simpa using ht : ‖-(Complex.I • v)‖ = 1)
      (by simp [he]), ← qRot hu hv] at h
  linarith

lemma qAllMix [NeZero d] (b : OrthonormalBasis (Fin d) ℂ (QVec d)) (i j : Fin d) :
    qAvg (fun x => ‖⟪b i, x⟫_ℂ‖ ^ 2 * ‖⟪b j, x⟫_ℂ‖ ^ 2) =
    (1 + if i = j then 1 else 0) * (qFourth (b 0) / 2) := by
  have h := b.orthonormal
  rw [← qRot (h.1 i) (h.1 0)]
  by_cases e : i = j
  · subst j
    simp only [ite_true]
    have he (x : QVec d) : ‖⟪b i, x⟫_ℂ‖ ^ 2 * ‖⟪b i, x⟫_ℂ‖ ^ 2 = ‖⟪b i, x⟫_ℂ‖ ^ 4 := by ring
    simp_rw [he]
    unfold qFourth
    ring
  · rw [ite_eq_right e, qOrthMix (h.1 i) (h.1 j) (h.inner_eq_zero e)]
    ring

lemma qWeighted [NeZero d] (b : OrthonormalBasis (Fin d) ℂ (QVec d)) (r : Fin d → ℝ) :
    qAvg (fun x => (∑ i, r i * ‖⟪b i, x⟫_ℂ‖ ^ 2) ^ 2) =
      ((∑ i, r i) ^ 2 + ∑ i, r i ^ 2) * (qFourth (b 0) / 2) := by
  let f := fun i j (x : QVec d) => (r i * r j) * (‖⟪b i, x⟫_ℂ‖ ^ 2 * ‖⟪b j, x⟫_ℂ‖ ^ 2)
  have he (x : QVec d) : (∑ i, r i * ‖⟪b i, x⟫_ℂ‖ ^ 2) ^ 2 = ∑ i, ∑ j, f i j x := by
    rw [sq, Finset.sum_mul]
    simp only [Finset.mul_sum, f, mul_mul_mul_comm (r _) (‖_‖ ^ 2) (r _)]
  have hf (i j) : Continuous (f i j) := by unfold f; fun_prop
  simp_rw [he]
  rw [qSum (fun i x => ∑ j, f i j x) (fun i => continuous_finsetSum _ (fun j _ => hf i j))]
  simp_rw [qSum (f _) (hf _)]
  unfold f
  simp_rw [qScale, qAllMix, ← mul_assoc, ← Finset.sum_mul]
  congr 1
  simp [mul_add, Finset.sum_add_distrib, mul_ite, Finset.sum_mul, Finset.mul_sum, sq]
  exact Finset.sum_comm

-- Parseval fixes the normalization by taking all spectral coefficients equal to one.
lemma qMoment [NeZero d] (b : OrthonormalBasis (Fin d) ℂ (QVec d)) (r : Fin d → ℝ) :
    qAvg (fun x => (∑ i, r i * ‖⟪b i, x⟫_ℂ‖ ^ 2) ^ 2) =
      ((∑ i, r i) ^ 2 + ∑ i, r i ^ 2) / ((d : ℝ) * (d + 1)) := by
  have he := qWeighted b (fun _ => 1)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, b.sum_sq_norm_inner_right] at he
  have ha : qAvg (fun x : QVec d => (‖x‖ ^ 2) ^ 2) = 1 := by
    rw [← qConst (d := d) 1]
    apply qCong
    intro v hv
    simp [hv]
  rw [ha] at he
  have hd := NeZero.pos d
  rw [qWeighted, eq_div_iff (by positivity)]
  linear_combination -((∑ i, r i) ^ 2 + ∑ i, r i ^ 2) * he

lemma qEval {A : Mat d} (h : A.IsHermitian) (v : QVec d) :
    trace (qR v * A) = ↑(∑ i, h.eigenvalues i * ‖⟪h.eigenvectorBasis i, v⟫_ℂ‖ ^ 2) := by
  rw [trace_mul_comm]
  conv_lhs => arg 1; lhs; rw [qSpec h]
  simp only [Finset.sum_mul, smul_mul_assoc, trace_sum, trace_smul, qR_pair, smul_eq_mul,
    Complex.ofReal_sum, Complex.ofReal_mul]

lemma qContR : Continuous (@qR d) :=
  (qU d).continuous.matrix_vecMulVec (qU d).continuous.star

lemma qContCh (E : Fin (d ^ 2) → Mat d) : Continuous (fun v => luders E (qR v)) := by
  unfold luders
  exact continuous_finsetSum _ fun i _ =>
    (continuous_const.mul qContR).mul continuous_const

lemma qContF (E : Fin (d ^ 2) → Mat d) : Continuous (fun v => qF E (qR v)) :=
  Complex.continuous_re.comp (qContR.mul (qContCh E)).matrix_trace

lemma qContEnt (h : isMIC E) : Continuous (fun v => vnEntropy (luders E (qR v))) := by
  have he {A : Mat d} (g : A.IsHermitian) :
      vnEntropy A = (trace (cfc Real.negMulLog A)).re := by
    have hh : cfc Real.negMulLog A = hfun Real.negMulLog A := by
      rw [g.cfc_eq, hfun, dite_eq_left g]
    rw [hh]
    rw [qHfun g, vnEntropy, dite_eq_left g, trace_sum, Complex.re_sum]
    simp [trace_smul, qR_trace, g.eigenvectorBasis.orthonormal.1]
  have hh (v) := (qChPos h (qRpos v)).isHermitian
  simp_rw [he (hh _)]
  exact Complex.continuous_re.comp ((qContCh E).cfc_of_mem_nhdsSet Real.negMulLog (s := Set.univ)
    Filter.univ_mem (fun v => (hh v).isSelfAdjoint) Real.continuous_negMulLog.continuousOn
    ).matrix_trace

lemma qTraceSum (h : isMIC E) : ∑ i, (trace (E i)).re = (d : ℝ) := by
  rw [← Complex.re_sum, ← trace_sum, h.2.2, trace_one, Fintype.card_fin, Complex.natCast_re]

lemma qFsum (h : isMIC E) (v : QVec d) :
    qF E (qR v) = ∑ i, (trace (qR v * hfun Real.sqrt (E i))).re ^ 2 := by
  rw [qF, luders, Finset.mul_sum, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← mul_assoc, qR_sand, smul_mul_assoc, trace_smul, smul_eq_mul,
    qEval (qRootPos (h.1 i)).1, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re, sq (_ : ℝ)]

lemma qFavg [NeZero d] (h : isMIC E) :
    qAvg (fun v => qF E (qR v)) = (Tsum E + d) / ((d : ℝ) * (d + 1)) := by
  let f := fun i (v : QVec d) => (trace (qR v * hfun Real.sqrt (E i))).re ^ 2
  have hf (i) : Continuous (f i) := (Complex.continuous_re.comp (qContR.mul (continuous_const (y := hfun Real.sqrt (E i)))).matrix_trace).pow 2
  have he (i) : qAvg (f i) =
      ((trace (hfun Real.sqrt (E i))).re ^ 2 + (trace (E i)).re) / ((d : ℝ) * (d + 1)) := by
    let g := (qRootPos (h.1 i)).1
    unfold f
    simp_rw [qEval g, Complex.ofReal_re]
    rw [qMoment, ← qTr g, ← qTrSq g, qRootSq (h.1 i)]
  simp_rw [qFsum h]
  rw [qSum f hf]
  simp_rw [he]
  rw [← Finset.sum_div, Finset.sum_add_distrib, qTraceSum h, Tsum]

-- Use the continuous expression for relative entropy on unit vectors.
noncomputable def qD (E : Fin (d ^ 2) → Mat d) (v : QVec d) :=
  Real.log ((d : ℝ) + 1) - vnEntropy (luders E (qR v)) - Real.log 2 * qF E (qR v)

lemma qDpoint (h : isMIC E) {v : QVec d} (hv : ‖v‖ = 1) :
    relEnt (luders E (qR v)) (sigmaP (qR v)) = qD E v := by
  rw [qPoint h (qRpos v) (qR_sq hv) (by simp [qR_trace, hv]), qD, mul_comm (Real.log 2)]

lemma qDzero (h : isMIC E) {v : QVec d} (hv : ‖v‖ = 1) :
    0 ≤ qD E v ∧ (qD E v = 0 → luders E (qR v) = sigmaP (qR v)) := by
  rw [← qDpoint h hv]
  have hs := qSigPos (qRpos v)
  have ht : trace (qR v) = 1 := by simp [qR_trace, hv]
  exact qKlein (qChPos h (qRpos v)) hs.isHermitian hs.eigenvalues_pos
    ((qChTrace h _).trans (ht.trans (qSigTrace ht).symm))

lemma qDavg [NeZero d] (h : isMIC E) :
    haarAvg d (fun P => relEnt (luders E P) (sigmaP P)) = qAvg (qD E) := by
  rw [qHaar]
  exact qCong fun _ hv => qDpoint h hv

lemma qDsign [NeZero d] (h : isMIC E) :
    0 ≤ qAvg (qD E) ∧ (qAvg (qD E) = 0 →
      ∀ v : QVec d, ‖v‖ = 1 → luders E (qR v) = sigmaP (qR v)) := by
  have hf : Continuous (qD E) :=
    (continuous_const.sub (qContEnt h)).sub (continuous_const.mul (qContF E))
  have hp := qAvg_zero hf (fun _ hv => (qDzero h hv).1)
  exact ⟨hp.1, fun hz v hv => (qDzero h hv).2 (hp.2 hz v hv)⟩

noncomputable def qDefect (E : Fin (d ^ 2) → Mat d) :=
  (Tsum E - d) * Real.log 2 / ((d : ℝ) * (d + 1))

lemma qIdentity [NeZero d] (h : isMIC E) :
    Bd d - haarAvg d (fun P => vnEntropy (luders E P)) = qAvg (qD E) + qDefect E := by
  have hd := NeZero.pos d
  rw [qHaar, Bd, qDefect]
  unfold qD
  rw [qSub (f := fun v => Real.log ((d : ℝ) + 1) - vnEntropy (luders E (qR v)))
    (g := fun v => Real.log 2 * qF E (qR v)) (continuous_const.sub (qContEnt h))
    (continuous_const.mul (qContF E)),
    qSub (f := fun _ => Real.log ((d : ℝ) + 1)) continuous_const (qContEnt h), qConst, qScale, qFavg h]
  field_simp
  ring

lemma qLeEffect (h : isMIC E) (i) (_ : i ∈ Finset.univ) :
    (trace (E i)).re ≤ (trace (hfun Real.sqrt (E i))).re ^ 2 := by
  simpa only [qRootSq (h.1 i)] using qRankBound (qRootPos (h.1 i))

lemma qDefNN (h : isMIC E) : 0 ≤ qDefect E := by
  have he := Finset.sum_le_sum (qLeEffect h)
  rw [qTraceSum h] at he
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr he)
    (Real.log_nonneg (by norm_num))) (by positivity)

lemma qSaturate [NeZero d] (h : isMIC E)
    (he : haarAvg d (fun P => vnEntropy (luders E P)) = Bd d) :
    Tsum E = d ∧ ∀ v : QVec d, ‖v‖ = 1 → luders E (qR v) = sigmaP (qR v) := by
  have hz := qIdentity h
  rw [he, sub_self, eq_comm] at hz
  obtain ⟨ha, hb⟩ := (add_eq_zero_iff_of_nonneg (qDsign h).1 (qDefNN h)).mp hz
  have hd := NeZero.pos d
  unfold qDefect at hb
  have hh := (div_eq_zero_iff.mp hb).resolve_right (by positivity)
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'), (qDsign h).2 ha⟩

noncomputable def qChan (E : Fin (d ^ 2) → Mat d) : Mat d →ₗ[ℂ] Mat d where
  toFun := luders E
  map_add' := by intros; simp [luders, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [luders, Finset.smul_sum]

noncomputable def qDep (d : ℕ) : Mat d →ₗ[ℂ] Mat d where
  toFun X := (1 / ((d : ℂ) + 1)) • (X + trace X • (1 : Mat d))
  map_add' := by
    intro X Y
    rw [trace_add, add_smul]
    module
  map_smul' := by
    intro c X
    rw [trace_smul, RingHom.id_apply]
    module

-- The MIC effects form a complex basis of the full matrix space.
lemma qBasisExt [NeZero d] (h : isMIC E) (hg : ∀ i, luders E (E i) = qDep d (E i)) :
    ∀ X, luders E X = qDep d X := by
  let b := basisOfLinearIndependentOfCardEqFinrank h.2.1 (by
    simp [Mat, Module.finrank_matrix, sq])
  have hb : ∀ i, qChan E (b i) = qDep d (b i) := by
    intro i
    simpa only [b, coe_basisOfLinearIndependentOfCardEqFinrank] using
      (show qChan E (E i) = qDep d (E i) from hg i)
  exact fun X => DFunLike.congr_fun (show qChan E = qDep d from b.ext hb) X

lemma qDepPure {v : QVec d} (hv : ‖v‖ = 1) :
    qDep d (qR v) = sigmaP (qR v) := by
  simp [qDep, qR_trace, hv, sigmaP, add_comm]

lemma qDepSat [NeZero d] (h : isMIC E)
    (ha : ∀ v : QVec d, ‖v‖ = 1 → luders E (qR v) = sigmaP (qR v)) :
    ∀ X, luders E X = qDep d X := by
  apply qBasisExt h
  intro i
  let g := (h.1 i).1
  have he (j) : qChan E (qR (g.eigenvectorBasis j)) = qDep d (qR (g.eigenvectorBasis j)) :=
    (ha _ (g.eigenvectorBasis.orthonormal.1 j)).trans
      (qDepPure (g.eigenvectorBasis.orthonormal.1 j)).symm
  change qChan E (E i) = _
  rw [qSpec g, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul, he]

lemma qRankEffects (h : isMIC E) (ht : Tsum E = d) (i) :
    ∃ v : QVec d, ‖v‖ = 1 ∧ E i = trace (E i) • qR v ∧
      ∀ X : Mat d, hfun Real.sqrt (E i) * X * hfun Real.sqrt (E i) =
        trace (qR v * X) • E i := by
  have hn : hfun Real.sqrt (E i) ≠ 0 := by
    intro e
    exact h.2.1.ne_zero i (by rw [← qRootSq (h.1 i), e, zero_mul])
  have he := (Finset.sum_eq_sum_iff_of_le (qLeEffect h)).mp
    ((qTraceSum h).trans ht.symm) i (Finset.mem_univ _)
  have hs := qRootSq (h.1 i)
  obtain ⟨v, hv, ha⟩ := qRankEq (qRootPos (h.1 i)) hn (by rw [hs]; exact he)
  rw [← Complex.coe_smul] at ha
  refine ⟨v, hv, ?_, fun X => ?_⟩
  · rw [← hs, ha, smul_mul_assoc, mul_smul_comm, qR_sq hv]
    simp [trace_smul, qR_trace, hv, smul_smul, -Complex.ofReal_mul]
  · conv_rhs => rhs; rw [← hs]
    rw [ha, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, qR_sand, smul_mul_assoc,
      mul_smul_comm, qR_sq hv]
    module

noncomputable def qCoeff (E : Fin (d ^ 2) → Mat d) (i j : Fin (d ^ 2)) : ℂ :=
  (1 / ((d : ℂ) + 1)) * ((if i = j then 1 else 0) + trace (E j))

lemma qExpansion (h : isMIC E) (j) :
    ∑ i, qCoeff E i j • E i = qDep d (E j) := by
  simp only [qCoeff, mul_smul, add_smul, ite_smul, one_smul, zero_smul]
  rw [← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.smul_sum, h.2.2]
  simp [qDep]

-- Compare the rank-one and depolarizing expansions coefficient by coefficient.
lemma qCompare (h : isMIC E) (ht : Tsum E = d)
    (hdp : ∀ X, luders E X = qDep d X) :
    ∃ v : Fin (d ^ 2) → QVec d, (∀ i, ‖v i‖ = 1) ∧
      (∀ i, E i = trace (E i) • qR (v i)) ∧
      ∀ i j, trace (qR (v i) * E j) = qCoeff E i j := by
  choose v hv hvE hx using qRankEffects h ht
  refine ⟨v, hv, hvE, fun i j => ?_⟩
  have he : (fun k => trace (qR (v k) * E j)) = (fun k => qCoeff E k j) := by
    apply h.2.1.fintypeLinearCombination_injective
    rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply, qExpansion h, ← hdp]
    exact Finset.sum_congr rfl fun k _ => (hx k (E j)).symm
  exact congrFun he i

lemma qDim [NeZero d] : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)

lemma qDimSucc (d : ℕ) : (d : ℂ) + 1 ≠ 0 := by
  exact_mod_cast (show d + 1 ≠ 0 by omega)

lemma qFromSat [NeZero d] (h : isMIC E) (ht : Tsum E = d)
    (hdp : ∀ X, luders E X = qDep d X) : isSIC E := by
  obtain ⟨v, hv, he, hc⟩ := qCompare h ht hdp
  have hn := qDim (d := d)
  have hm := qDimSucc d
  have ht' (i) : trace (E i) = 1 / (d : ℂ) := by
    have hi := hc i i
    have ha : qR (v i) * E i = E i := by
      conv_lhs => rhs; rw [he i]
      rw [mul_smul_comm, qR_sq (hv i), ← he]
    rw [ha, qCoeff, ite_eq_left rfl] at hi
    field_simp at hi ⊢
    linear_combination hi
  constructor
  · intro i
    exact ⟨_, qRankOne (v i) (hv i), by simpa only [ht' i] using he i⟩
  · intro i j
    conv_lhs => arg 1; lhs; rw [he i]
    rw [smul_mul_assoc, trace_smul, smul_eq_mul, hc, qCoeff, ht' i, ht' j]
    field_simp

-- For the converse, compute the positive square root of a scaled projector.
lemma qSICSand (h : isMIC E) {i} {v : QVec d} (hv : ‖v‖ = 1)
    (he : E i = (1 / (d : ℂ)) • qR v) (X : Mat d) :
    hfun Real.sqrt (E i) * X * hfun Real.sqrt (E i) = trace (qR v * X) • E i := by
  let c := Real.sqrt (1 / (d : ℝ))
  have hc : (c : ℂ) * c = 1 / (d : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, show c ^ 2 = _ from Real.sq_sqrt (by positivity : 0 ≤ 1 / (d : ℝ))]
    push_cast
    rfl
  have hr : hfun Real.sqrt (E i) = (c : ℂ) • qR v := by
    rw [qRoot (h.1 i), CFC.sqrt_eq_iff _ _ (h.1 i).nonneg
      ((qRpos v).smul (Complex.zero_le_real.mpr (Real.sqrt_nonneg _))).nonneg]
    rw [smul_mul_assoc, mul_smul_comm, qR_sq hv, smul_smul, hc, he]
  rw [hr, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, qR_sand, smul_smul, hc, he,
    smul_comm]

lemma qSICChannel [NeZero d] (h : isMIC E) (hs : isSIC E) :
    ∀ X, luders E X = qDep d X := by
  have hR (i) : ∃ v : QVec d, ‖v‖ = 1 ∧ E i = (1 / (d : ℂ)) • qR v := by
    obtain ⟨P, hp, he⟩ := hs.1 i
    obtain ⟨v, hv, rfl⟩ := qRankDecomp hp
    exact ⟨v, hv, he⟩
  apply qBasisExt h
  intro j
  obtain ⟨w, hw, hwE⟩ := hR j
  have ht : trace (E j) = 1 / (d : ℂ) := by rw [hwE]; simp [trace_smul, qR_trace, hw]
  rw [← qExpansion h, luders]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨v, hv, he⟩ := hR i
  rw [qSICSand h hv he]
  have hi := hs.2 i j
  rw [he, smul_mul_assoc, trace_smul, smul_eq_mul] at hi
  have hn := qDim (d := d)
  have hm := qDimSucc d
  congr 1
  rw [qCoeff, ht]
  field_simp at hi ⊢
  linear_combination hi

lemma qEntPure (h : isMIC E) (hc : ∀ X, luders E X = qDep d X)
    (v : QVec d) (hv : ‖v‖ = 1) : vnEntropy (luders E (qR v)) = Bd d := by
  have ht : trace (qR v) = 1 := by simp [qR_trace, hv]
  have he : luders E (qR v) = sigmaP (qR v) := (hc _).trans (qDepPure hv)
  have hf : qF E (qR v) = 2 / ((d : ℝ) + 1) := by
    rw [qF, he, sigmaP, mul_smul_comm, mul_add, mul_one, qR_sq hv, trace_smul, trace_add,
      ht, smul_eq_mul]
    have hx : 1 / ((d : ℂ) + 1) * (1 + 1) = ↑(2 / ((d : ℝ) + 1) : ℝ) := by
      push_cast
      ring
    rw [hx, Complex.ofReal_re]
  have hz := qPoint h (qRpos v) (qR_sq hv) ht
  rw [hf, he] at hz
  simp only [relEnt, sub_self, mul_zero, trace_zero, Complex.zero_re] at hz
  rw [he, Bd]
  linear_combination hz

lemma qConverse [NeZero d] (h : isMIC E) (hs : isSIC E) :
    haarAvg d (fun P => vnEntropy (luders E P)) = Bd d := by
  rw [qHaar, ← qConst (d := d) (Bd d)]
  exact qCong (qEntPure h (qSICChannel h hs))

theorem wishpool_solution : wishpool_target_prop := by
  intro d hd E hE
  have : NeZero d := ⟨by omega⟩
  rw [qDavg hE]
  refine ⟨qIdentity hE, (qDsign hE).1, qDefNN hE, ⟨?_, qConverse hE⟩, ?_⟩
  · intro he
    obtain ⟨ht, hp⟩ := qSaturate hE he
    exact qFromSat hE ht (qDepSat hE hp)
  · intro he
    exact qDepSat hE (qSaturate hE he).2
