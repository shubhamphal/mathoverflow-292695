module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

namespace Mathoverflow292695

/-- Closed Euclidean upper half-space `{x ∈ ℝ^d : 0 ≤ x_0}`, the local model for smooth
`d`-dimensional manifolds with boundary (including empty boundary when charts lie in `0 < x_0`). -/
def HalfSpace (d : ℕ) : Set (Fin d → ℝ) :=
  { x | ∀ i : Fin d, i.1 = 0 → 0 ≤ x i }

/-- Orientation-preserving conformal linear maps `CO(G, H) = {λ R : R ∈ SO(G, H), λ > 0}` between
oriented `d`-dimensional inner product spaces with positive-definite Gram matrices `G` and `H`. -/
def ConformalMatrices {d : ℕ} (G H : Matrix (Fin d) (Fin d) ℝ) :
    Set (Matrix (Fin d) (Fin d) ℝ) :=
  { L | 0 < L.det ∧ ∃ c : ℝ, 0 < c ∧ L.transpose * H * L = (c ^ 2) • G }

/-- Hilbert-Schmidt distance on `Hom((ℝ^d, G), (ℝ^d, H))` induced by the metrics `G` and `H`. -/
noncomputable def homDist {d : ℕ} (G H A B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Real.sqrt (Matrix.trace (G⁻¹ * (A - B).transpose * H * (A - B)))

/-- Pointwise distance from a linear map `A` to the conformal cone `CO(G, H)`. -/
noncomputable def distToCO {d : ℕ} (G H A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sInf (homDist G H A '' ConformalMatrices G H)

/-- Coordinate map in `ℝ^d` induced by two half-space charts and a map `f : M → N`. -/
noncomputable def chartRep {d : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (e₁ : OpenPartialHomeomorph M (HalfSpace d)) (e₂ : OpenPartialHomeomorph N (HalfSpace d))
    (f : M → N) (u : Fin d → ℝ) : Fin d → ℝ :=
  @dite _ (u ∈ HalfSpace d) (Classical.propDecidable _)
    (fun hu => (e₂ (f (e₁.symm ⟨u, hu⟩))).1) (fun _ => 0)

/-- Local Jacobian matrix of `f : M → N` at `x : M` in half-space charts `e₁` and `e₂`. -/
noncomputable def localJacobian {d : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (e₁ : OpenPartialHomeomorph M (HalfSpace d)) (e₂ : OpenPartialHomeomorph N (HalfSpace d))
    (f : M → N) (x : M) : Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix' (fderivWithin ℝ (chartRep e₁ e₂ f) (HalfSpace d) (e₁ x).1).toLinearMap

/-- Smooth oriented `d`-dimensional Riemannian manifold-with-boundary structure on `M`. -/
structure OrientedRiemannianStructure (d : ℕ) (M : Type)
    [TopologicalSpace M] [MeasurableSpace M] where
  charts : Set (OpenPartialHomeomorph M (HalfSpace d))
  cover : ∀ x : M, ∃ e ∈ charts, x ∈ e.source
  smooth_transition : ∀ e₁ ∈ charts, ∀ e₂ ∈ charts, ∀ x ∈ e₁.source ∩ e₂.source,
    ContDiffWithinAt ℝ (⊤ : ℕ∞) (chartRep e₁ e₂ id) (HalfSpace d) (e₁ x).1 ∧
      0 < (localJacobian e₁ e₂ id x).det
  metric : OpenPartialHomeomorph M (HalfSpace d) → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ
  metric_posDef : ∀ e ∈ charts, ∀ u ∈ e.target, (metric e u.1).PosDef
  metric_smooth : ∀ e ∈ charts, ∀ i j : Fin d,
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u => metric e u i j) (Subtype.val '' e.target)
  metric_compat : ∀ e₁ ∈ charts, ∀ e₂ ∈ charts, ∀ x ∈ e₁.source ∩ e₂.source,
    metric e₁ (e₁ x).1 = (localJacobian e₁ e₂ id x).transpose * metric e₂ (e₂ x).1 *
      localJacobian e₁ e₂ id x
  vol : MeasureTheory.Measure M
  vol_chart : ∀ e ∈ charts, ∀ s : Set M, MeasurableSet s → s ⊆ e.source →
    vol s = ∫⁻ u in (fun y => (e y).1) '' s,
      ENNReal.ofReal (Real.sqrt ((metric e u).det)) ∂MeasureTheory.volume

/-- Smooth immersions `f : M → N` between smooth `d`-dimensional manifolds with boundary. -/
def IsSmoothImmersion {d : ℕ} {M N : Type} [TopologicalSpace M] [MeasurableSpace M]
    [TopologicalSpace N] [MeasurableSpace N]
    (gM : OrientedRiemannianStructure d M) (gN : OrientedRiemannianStructure d N)
    (f : M → N) : Prop :=
  Continuous f ∧ ∀ x : M, ∀ e₁ ∈ gM.charts, x ∈ e₁.source →
    ∀ e₂ ∈ gN.charts, f x ∈ e₂.source →
      ContDiffWithinAt ℝ (⊤ : ℕ∞) (chartRep e₁ e₂ f) (HalfSpace d) (e₁ x).1 ∧
        Function.Injective (fderivWithin ℝ (chartRep e₁ e₂ f) (HalfSpace d) (e₁ x).1)

/-- Smooth conformal immersions `f : M → N` satisfying `f^* gN = c(x)^2 gM` with `c(x) > 0`. -/
def IsSmoothConformalImmersion {d : ℕ} {M N : Type} [TopologicalSpace M] [MeasurableSpace M]
    [TopologicalSpace N] [MeasurableSpace N]
    (gM : OrientedRiemannianStructure d M) (gN : OrientedRiemannianStructure d N)
    (f : M → N) : Prop :=
  IsSmoothImmersion gM gN f ∧ ∀ x : M, ∀ e₁ ∈ gM.charts, x ∈ e₁.source →
    ∀ e₂ ∈ gN.charts, f x ∈ e₂.source → ∃ c : ℝ, 0 < c ∧
      (localJacobian e₁ e₂ f x).transpose * gN.metric e₂ (e₂ (f x)).1 * localJacobian e₁ e₂ f x =
        (c ^ 2) • gM.metric e₁ (e₁ x).1

/-- Pointwise conformal distortion `dist(df_x, CO(gM_x, gN_{f(x)}))` of a map `f : M → N`. -/
noncomputable def pointwiseDistortion {d : ℕ} {M N : Type}
    [TopologicalSpace M] [MeasurableSpace M] [TopologicalSpace N] [MeasurableSpace N]
    (gM : OrientedRiemannianStructure d M) (gN : OrientedRiemannianStructure d N)
    (f : M → N) (x : M) : ℝ :=
  let e₁ := Classical.choose (gM.cover x)
  let e₂ := Classical.choose (gN.cover (f x))
  distToCO (gM.metric e₁ (e₁ x).1) (gN.metric e₂ (e₂ (f x)).1) (localJacobian e₁ e₂ f x)

/-- Conformal `L^p` distortion energy `E_p(f) = ∫_M dist^p(df_x, CO(gM_x, gN_{f(x)})) dVol_{gM}`. -/
noncomputable def conformalEnergy {d : ℕ} {M N : Type}
    [TopologicalSpace M] [MeasurableSpace M] [TopologicalSpace N] [MeasurableSpace N]
    (gM : OrientedRiemannianStructure d M) (gN : OrientedRiemannianStructure d N)
    (p : ℝ) (f : M → N) : ℝ :=
  ∫ x : M, pointwiseDistortion gM gN f x ^ p ∂gM.vol

/-- A manifold-with-boundary atlas has empty boundary when every chart image lies in the open
half-space `{u ∈ ℝ^d : 0 < u_0}`. On a compact space this certifies a closed manifold. -/
def IsClosedManifold {d : ℕ} {M : Type} [TopologicalSpace M] [MeasurableSpace M]
    (gM : OrientedRiemannianStructure d M) : Prop :=
  ∀ e ∈ gM.charts, ∀ x ∈ e.source, ∀ i : Fin d, i.1 = 0 → 0 < (e x).1 i

/-- Orientation-preserving smooth immersions (`det df_x > 0` in every pair of oriented charts). -/
def IsOrientationPreservingImmersion {d : ℕ} {M N : Type}
    [TopologicalSpace M] [MeasurableSpace M] [TopologicalSpace N] [MeasurableSpace N]
    (gM : OrientedRiemannianStructure d M) (gN : OrientedRiemannianStructure d N)
    (f : M → N) : Prop :=
  IsSmoothImmersion gM gN f ∧ ∀ x : M, ∀ e₁ ∈ gM.charts, x ∈ e₁.source →
    ∀ e₂ ∈ gN.charts, f x ∈ e₂.source → 0 < (localJacobian e₁ e₂ f x).det

/-- Orientation-preserving smooth diffeomorphisms between oriented Riemannian manifolds. -/
def IsSmoothOrientedDiffeo {d : ℕ} {M N : Type}
    [TopologicalSpace M] [MeasurableSpace M] [TopologicalSpace N] [MeasurableSpace N]
    (gM : OrientedRiemannianStructure d M) (gN : OrientedRiemannianStructure d N)
    (f : M → N) : Prop :=
  ∃ fInv : N → M, Function.LeftInverse fInv f ∧ Function.RightInverse fInv f ∧
    IsOrientationPreservingImmersion gM gN f ∧ IsOrientationPreservingImmersion gN gM fInv

/-- Singular values `σ_0(A) ≥ σ_1(A) ≥ … ≥ σ_{d-1}(A) ≥ 0` of a real `d × d` matrix `A`, defined
as the nonnegative square roots of the descending eigenvalues of `A^T A`. -/
noncomputable def singularValues {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) : ℝ :=
  Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvalues₀
    (Fin.cast (Fintype.card_fin d).symm i))

/-- Signed singular trace `σ_0(A) + … + σ_{d-2}(A) + sgn_+(det A) σ_{d-1}(A)`, where `sgn_+(t)` is
`-1` when `t < 0` and `+1` when `t ≥ 0`. -/
noncomputable def signedSingularTrace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d,
    (@ite ℝ (i.1 + 1 = d ∧ A.det < 0) (Classical.propDecidable _) (-1) 1) * singularValues A i
private noncomputable def posDefRpow {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
   (hG : G.PosDef) (s : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
 let U : Matrix (Fin d) (Fin d) ℝ := hG.1.eigenvectorUnitary
 U * Matrix.diagonal (fun i => hG.1.eigenvalues i ^ s) * U.transpose
section

open Matrix Finset Filter
private lemma s1_h {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsHermitian) :
   let U : Matrix (Fin d) (Fin d) ℝ := hS.eigenvectorUnitary
   U * U.transpose = 1 ∧ U.transpose * U = 1 :=
 ⟨by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hS.eigenvectorUnitary.2,
  by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hS.eigenvectorUnitary.2⟩
private lemma posDefRpow_transpose {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
   (hG : G.PosDef) (s : ℝ) : (posDefRpow hG s).transpose = posDefRpow hG s := by
 simp [posDefRpow, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
private lemma posDefRpow_mul {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
   (hG : G.PosDef) (s t : ℝ) : posDefRpow hG s * posDefRpow hG t = posDefRpow hG (s + t) := by
 simp only [posDefRpow, Matrix.mul_assoc]
 rw [← Matrix.mul_assoc (hG.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ).transpose,
   (s1_h hG.1).2, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
 simp_rw [← Real.rpow_add (hG.eigenvalues_pos _)]
private lemma posDefRpow_zero {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) :
   posDefRpow hG 0 = 1 := by
 simp [posDefRpow, (s1_h hG.1).1]
private lemma posDefRpow_one {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) :
   posDefRpow hG 1 = G := by
 have h := hG.1.spectral_theorem
 simp only [Unitary.conjStarAlgAut_apply, Real.rpow_one, posDefRpow,
   RCLike.ofReal_real_eq_id] at h ⊢
 simpa [star_eq_conjTranspose] using h.symm
private lemma posDefRpow_det_pos {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
   (hG : G.PosDef) (s : ℝ) : 0 < (posDefRpow hG s).det := by
 dsimp [posDefRpow]; rw [det_mul, det_mul, det_transpose, det_diagonal, mul_right_comm, ← sq]
 refine mul_pos (sq_pos_of_ne_zero fun h => ?_)
   (prod_pos fun i _ => Real.rpow_pos_of_pos (hG.eigenvalues_pos i) s)
 simpa [det_mul, h] using congrArg det (s1_h hG.1).1
private lemma s1_v {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) :
   posDefRpow hG (1 / 2) * posDefRpow hG (1 / 2) = G ∧
   posDefRpow hG (-(1 / 2)) * posDefRpow hG (1 / 2) = 1 ∧
   (posDefRpow hG (1 / 2))⁻¹ = posDefRpow hG (-(1 / 2)) := by
 have h : posDefRpow hG (1 / 2) * posDefRpow hG (-(1 / 2)) = 1 := by
   rw [posDefRpow_mul, add_neg_cancel, posDefRpow_zero]
 exact ⟨by rw [posDefRpow_mul, add_halves, posDefRpow_one], mul_eq_one_comm.mp h,
   inv_eq_right_inv h⟩
private lemma s1_m {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
   (∑ i, ∑ j, M i j ^ 2) = (M.transpose * M).trace := by
 rw [sum_comm]; simp [trace, Matrix.diag, mul_apply, sq]
private lemma s1_k {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ ∑ i, ∑ j, M i j ^ 2 :=
 sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
private lemma s1_i {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
   M i j ^ 2 ≤ ∑ a, ∑ b, M a b ^ 2 :=
 (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ j)).trans
   (single_le_sum (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))
private lemma s1_y {d : ℕ} {v : Fin d → ℝ} (hv : v ≠ 0) : 0 < ∑ r, v r ^ 2 :=
 lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) fun h => hv (funext fun r =>
   sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h.symm r (mem_univ r)))
private lemma s1_o {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
   homDist 1 1 A B = Real.sqrt (∑ i, ∑ j, (A - B) i j ^ 2) := by
 simp only [homDist, inv_one, Matrix.one_mul, Matrix.mul_one, ← s1_m]
private lemma s1_a {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
   BddBelow (homDist 1 1 A '' ConformalMatrices 1 1) :=
 ⟨0, by rintro _ ⟨_, -, rfl⟩; exact Real.sqrt_nonneg _⟩
private lemma s1_e (d : ℕ) : (ConformalMatrices (1 : Matrix (Fin d) (Fin d) ℝ) 1).Nonempty :=
 ⟨1, by simp, 1, zero_lt_one, by simp⟩
private lemma s1_b {d : ℕ} {G H J₁ J₂ : Matrix (Fin d) (Fin d) ℝ}
   (hJ₁ : 0 < J₁.det) (hJ₂ : 0 < J₂.det) :
   (∀ A B, homDist (J₁.transpose * G * J₁) (J₂.transpose * H * J₂)
     (J₂⁻¹ * A * J₁) (J₂⁻¹ * B * J₁) = homDist G H A B) ∧
   (∀ L, J₂⁻¹ * L * J₁ ∈ ConformalMatrices (J₁.transpose * G * J₁) (J₂.transpose * H * J₂) ↔
     L ∈ ConformalMatrices G H) := by
 have r1 : J₁ * J₁⁻¹ = 1 := J₁.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hJ₁.ne')
 have r2 : J₂ * J₂⁻¹ = 1 := J₂.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hJ₂.ne')
 have t1 : J₁.transpose⁻¹ * J₁.transpose = 1 :=
   J₁.transpose.nonsing_inv_mul (by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr hJ₁.ne')
 have t2 : J₂⁻¹.transpose * J₂.transpose = 1 := by rw [← transpose_mul, r2, transpose_one]
 have hq : ∀ D : Matrix (Fin d) (Fin d) ℝ,
     (J₂⁻¹ * D * J₁).transpose * (J₂.transpose * H * J₂) * (J₂⁻¹ * D * J₁) =
       J₁.transpose * (D.transpose * H * D) * J₁ := fun D => by
   simp only [transpose_mul, Matrix.mul_assoc]
   rw [← Matrix.mul_assoc J₂⁻¹.transpose, t2, Matrix.one_mul, ← Matrix.mul_assoc J₂, r2,
     Matrix.one_mul]
 refine ⟨fun A B => ?_, fun L => ?_⟩
 · unfold homDist; congr 1
   rw [← sub_mul, ← mul_sub, Matrix.mul_inv_rev, Matrix.mul_inv_rev]; set K := J₂⁻¹ * (A - B) * J₁
   have hm : J₁⁻¹ * (G⁻¹ * J₁.transpose⁻¹) * K.transpose * (J₂.transpose * H * J₂) * K =
       J₁⁻¹ * (G⁻¹ * (A - B).transpose * H * (A - B) * J₁) :=
     calc _ = J₁⁻¹ * G⁻¹ * J₁.transpose⁻¹ * (K.transpose * (J₂.transpose * H * J₂) * K) := by
           simp only [Matrix.mul_assoc]
       _ = _ := by
           rw [hq]; simp only [Matrix.mul_assoc]
           rw [← Matrix.mul_assoc J₁.transpose⁻¹, t1, Matrix.one_mul]
   rw [hm, trace_mul_comm J₁⁻¹]; simp [Matrix.mul_assoc, r1]
 · have d2 : 0 < J₂⁻¹.det := pos_of_mul_pos_right
     (by rw [← det_mul, r2, det_one]; exact zero_lt_one) hJ₂.le
   refine ⟨fun ⟨hd, c, hc, he⟩ => ⟨?_, c, hc, ?_⟩, fun ⟨hd, c, hc, he⟩ => ⟨?_, c, hc, ?_⟩⟩
   · rw [det_mul, det_mul] at hd; exact pos_of_mul_pos_right (pos_of_mul_pos_left hd hJ₁.le) d2.le
   · have hm := congrArg (fun M => J₁.transpose⁻¹ * M * J₁⁻¹) ((hq L).symm.trans he)
     simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, r1, Matrix.mul_one] at hm
     rwa [← Matrix.mul_assoc J₁.transpose⁻¹, ← Matrix.mul_assoc J₁.transpose⁻¹, t1, Matrix.one_mul,
       Matrix.one_mul, ← Matrix.mul_assoc] at hm
   · rw [det_mul, det_mul]; exact mul_pos (mul_pos d2 hd) hJ₁
   · rw [hq, he, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
/-- Chart invariance of fiberwise conformal distance `distToCO`: oriented basis changes
`G' = J₁^T G J₁`, `H' = J₂^T H J₂`, `A' = J₂⁻¹ A J₁` preserve `distToCO` identically. -/
theorem distToCO_chart_invariant {d : ℕ} {G H J₁ J₂ : Matrix (Fin d) (Fin d) ℝ}
    (hJ₁ : 0 < J₁.det) (hJ₂ : 0 < J₂.det) (A : Matrix (Fin d) (Fin d) ℝ) :
    distToCO (J₁.transpose * G * J₁) (J₂.transpose * H * J₂) (J₂⁻¹ * A * J₁) =
      distToCO G H A := by
  obtain ⟨hd, hm⟩ := s1_b (G := G) (H := H) hJ₁ hJ₂
  have h1l : J₁⁻¹ * J₁ = 1 := J₁.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hJ₁.ne')
  have h2l : J₂⁻¹ * J₂ = 1 := J₂.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hJ₂.ne')
  unfold distToCO; congr 1; ext r; constructor
  · rintro ⟨M, hM, rfl⟩
    have hr : J₂⁻¹ * (J₂ * M * J₁⁻¹) * J₁ = M := by
      simp only [Matrix.mul_assoc]
      rw [h1l, Matrix.mul_one, ← Matrix.mul_assoc, h2l, Matrix.one_mul]
    exact ⟨_, (hm _).mp (hr.symm ▸ hM), by simpa [hr] using (hd A (J₂ * M * J₁⁻¹)).symm⟩
  · rintro ⟨L, hL, rfl⟩; exact ⟨J₂⁻¹ * L * J₁, (hm L).mpr hL, hd A L⟩
private lemma s1_B {d : ℕ} {G H : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) (hH : H.PosDef) :
   let P := posDefRpow hG (-(1 / 2))
   let Q := posDefRpow hH (1 / 2)
   (∀ A B, homDist G H A B = homDist 1 1 (Q * A * P) (Q * B * P)) ∧
   (∀ L, L ∈ ConformalMatrices G H ↔ Q * L * P ∈ ConformalMatrices 1 1) ∧
   (∀ A, distToCO G H A = distToCO 1 1 (Q * A * P)) := by
 obtain ⟨hG2, hGl, -⟩ := s1_v hG
 obtain ⟨hH2, hHl, hHi⟩ := s1_v hH
 set P := posDefRpow hG (-(1 / 2)); set R := posDefRpow hG (1 / 2); set Q := posDefRpow hH (1 / 2)
 have h1 : R.transpose * 1 * R = G := by rw [posDefRpow_transpose, Matrix.mul_one, hG2]
 have h2 : Q.transpose * 1 * Q = H := by rw [posDefRpow_transpose, Matrix.mul_one, hH2]
 have hk : ∀ X, Q⁻¹ * (Q * X * P) * R = X := fun X => by
   rw [hHi]; simp only [Matrix.mul_assoc]
   rw [hGl, Matrix.mul_one, ← Matrix.mul_assoc, hHl, Matrix.one_mul]
 have d1 := posDefRpow_det_pos hG (1 / 2); have d2 := posDefRpow_det_pos hH (1 / 2)
 obtain ⟨hd, hm⟩ := s1_b (G := 1) (H := 1) d1 d2
 refine ⟨fun A B => ?_, fun L => ?_, fun A => ?_⟩
 · have h := hd (Q * A * P) (Q * B * P); rwa [h1, h2, hk, hk] at h
 · have h := hm (Q * L * P); rwa [h1, h2, hk] at h
 · have h := distToCO_chart_invariant (G := 1) (H := 1) d1 d2 (Q * A * P); rwa [h1, h2, hk] at h
private lemma s1_c {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) :
   L ∈ ConformalMatrices 1 1 ↔ ∃ c : ℝ, 0 < c ∧
     ∃ R : Matrix (Fin d) (Fin d) ℝ, 0 < R.det ∧ R.transpose * R = 1 ∧ L = c • R := by
 refine ⟨fun ⟨hd, c, hc, he⟩ => ⟨c, hc, c⁻¹ • L, ?_, ?_,
   by rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]⟩, ?_⟩
 · rw [det_smul, Fintype.card_fin]; exact mul_pos (pow_pos (inv_pos.mpr hc) d) hd
 · rw [Matrix.mul_one] at he; simp [he, smul_smul, sq, hc.ne']
 · rintro ⟨c, hc, R, hd, hr, rfl⟩
   exact ⟨by rw [det_smul, Fintype.card_fin]; exact mul_pos (pow_pos hc d) hd, c, hc,
     by simp [smul_smul, sq, hr]⟩
private lemma s1_n {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℝ) :
   Real.sqrt (∑ i, ∑ j, (X i j + Y i j) ^ 2) ≤
     Real.sqrt (∑ i, ∑ j, X i j ^ 2) + Real.sqrt (∑ i, ∑ j, Y i j ^ 2) := by
 have hcs : ∑ i, ∑ j, X i j * Y i j ≤
     Real.sqrt (∑ i, ∑ j, X i j ^ 2) * Real.sqrt (∑ i, ∑ j, Y i j ^ 2) :=
   (sum_le_sum fun i _ => Real.sum_mul_le_sqrt_mul_sqrt univ (X i) (Y i)).trans
     ((Real.sum_mul_le_sqrt_mul_sqrt univ _ _).trans_eq (by
       congr 2 <;> refine sum_congr rfl fun _ _ =>
         Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)))
 refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
 rw [add_sq, Real.sq_sqrt (s1_k X), Real.sq_sqrt (s1_k Y)]
 have he : ∑ i, ∑ j, (X i j + Y i j) ^ 2 =
     (∑ i, ∑ j, X i j ^ 2) + (∑ i, ∑ j, Y i j ^ 2) + 2 * ∑ i, ∑ j, X i j * Y i j := by
   simp_rw [mul_sum, ← sum_add_distrib]
   exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
 linarith
private lemma s1_d {d : ℕ} (hd : 1 ≤ d) :
   IsClosed (ConformalMatrices (1 : Matrix (Fin d) (Fin d) ℝ) 1 ∪ {0}) := by
 have dp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
 suffices ConformalMatrices (1 : Matrix (Fin d) (Fin d) ℝ) 1 ∪ {0} =
     {L | 0 ≤ L.det ∧ L.transpose * L = ((∑ i, ∑ j, L i j ^ 2) / (d : ℝ)) • 1} by
   rw [this]; exact (isClosed_le continuous_const continuous_id.matrix_det).inter
     (isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id)
       (((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
         ((continuous_apply j).comp (continuous_apply i)).pow 2).div_const (d : ℝ)).smul
         continuous_const))
 ext L; refine ⟨?_, fun ⟨h, he⟩ => (eq_or_ne L 0).symm.imp (fun hL => ?_) id⟩
 · rintro (⟨h, c, -, he⟩ | rfl)
   · rw [Matrix.mul_one] at he; exact ⟨h.le, by rw [s1_m, he, trace_smul, trace_one,
       Fintype.card_fin, smul_eq_mul, mul_div_cancel_right₀ _ dp.ne']⟩
   · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩; exact ⟨by rw [det_zero], by simp⟩
 · have hf : 0 < ∑ i, ∑ j, L i j ^ 2 := lt_of_le_of_ne (s1_k L) fun z => hL (Matrix.ext
     fun i j => sq_eq_zero_iff.mp (le_antisymm (z ▸ s1_i L i j) (sq_nonneg _)))
   set c := Real.sqrt ((∑ i, ∑ j, L i j ^ 2) / d)
   have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hf dp)
   have c2 : c ^ 2 = (∑ i, ∑ j, L i j ^ 2) / d := Real.sq_sqrt (div_nonneg hf.le dp.le)
   refine ⟨lt_of_le_of_ne h fun z => (pow_pos (sq_pos_of_pos hc) d).ne' ?_, c, hc,
     by simpa [c2] using he⟩
   simpa [det_mul, ← sq, ← z, ← c2] using (congrArg det he).symm
/-- Fundamental metric, scaling, Lipschitz, and vanishing properties of `distToCO G H` for
positive-definite Gram matrices `G` and `H` in dimension `d ≥ 1`. -/
theorem distToCO_basic_properties {d : ℕ} (hd : 1 ≤ d) {G H : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.PosDef) (hH : H.PosDef) (A B : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ distToCO G H A ∧
      distToCO G H A ≤ homDist G H A 0 ∧
      |distToCO G H A - distToCO G H B| ≤ homDist G H A B ∧
      (∀ c : ℝ, 0 < c → distToCO G H (c • A) = c * distToCO G H A) ∧
      (∀ a b : ℝ, 0 < a → 0 < b →
        distToCO ((a ^ 2) • G) ((b ^ 2) • H) A = (b / a) * distToCO G H A) ∧
      (distToCO G H A = 0 ↔ A = 0 ∨ A ∈ ConformalMatrices G H) := by
  obtain ⟨wd, wm, wc⟩ := s1_B hG hH
  set P := posDefRpow hG (-(1 / 2)); set Q := posDefRpow hH (1 / 2)
  have hnn : ∀ X : Matrix (Fin d) (Fin d) ℝ, 0 ≤ distToCO 1 1 X := fun X =>
    le_csInf ((s1_e d).image _) (by rintro _ ⟨_, -, rfl⟩; exact Real.sqrt_nonneg _)
  have sh : ∀ {c : ℝ}, 0 < c → ∀ X Y : Matrix (Fin d) (Fin d) ℝ,
      homDist 1 1 (c • X) (c • Y) = c * homDist 1 1 X Y := fun {c} hc X Y => by
    simp only [s1_o, ← smul_sub, Matrix.smul_apply, smul_eq_mul, mul_pow, ← mul_sum,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have sc : ∀ {c : ℝ}, 0 < c → ∀ {L : Matrix (Fin d) (Fin d) ℝ},
      L ∈ ConformalMatrices 1 1 → c • L ∈ ConformalMatrices 1 1 := fun {c} hc {_} ⟨hl, s, hs, he⟩ =>
    ⟨by rw [det_smul, Fintype.card_fin]; exact mul_pos (pow_pos hc d) hl, c * s, mul_pos hc hs, by
      simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, he, smul_smul]; congr 1; ring⟩
  have ht : ∀ X Y Z : Matrix (Fin d) (Fin d) ℝ,
      homDist 1 1 X Z ≤ homDist 1 1 X Y + homDist 1 1 Y Z := fun X Y Z => by
    simpa only [s1_o, show X - Z = (X - Y) + (Y - Z) by abel, Matrix.add_apply] using
      s1_n (X - Y) (Y - Z)
  have hz : ∀ X : Matrix (Fin d) (Fin d) ℝ, distToCO 1 1 X ≤ homDist 1 1 X 0 := fun X => by
    refine le_of_forall_pos_le_add fun e he => ?_
    set r := homDist (1 : Matrix (Fin d) (Fin d) ℝ) 1 0 1
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have hp : 0 < e / (r + 1) := div_pos he (by linarith)
    refine (csInf_le (s1_a X) ⟨(e / (r + 1)) • 1,
      sc hp ⟨by simp, 1, zero_lt_one, by simp⟩, rfl⟩).trans ((ht X 0 _).trans ?_)
    have h0 := sh hp 0 1; rw [smul_zero] at h0
    rw [h0, add_le_add_iff_left, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
  have hl : ∀ X Y : Matrix (Fin d) (Fin d) ℝ,
      distToCO 1 1 X - distToCO 1 1 Y ≤ homDist 1 1 X Y := fun X Y => by
    have : distToCO 1 1 X - homDist 1 1 X Y ≤ distToCO 1 1 Y := le_csInf ((s1_e d).image _) (by
      rintro _ ⟨L, hL, rfl⟩
      have h1 : distToCO 1 1 X ≤ homDist 1 1 X L := csInf_le (s1_a X) ⟨L, hL, rfl⟩
      linarith [ht X Y L])
    linarith
  have sm : ∀ (X : Matrix (Fin d) (Fin d) ℝ) {c : ℝ}, 0 < c →
      distToCO G H (c • X) = c * distToCO G H X := fun X {c} hc => by
    rw [wc (c • X), wc X, Matrix.mul_smul, Matrix.smul_mul]
    set W := Q * X * P; have ne := (s1_e d).image (homDist 1 1 W)
    have im : homDist 1 1 (c • W) '' ConformalMatrices 1 1 =
        (c * ·) '' (homDist 1 1 W '' ConformalMatrices 1 1) := Set.ext fun _ =>
      ⟨fun ⟨L, hL, h⟩ => ⟨_, ⟨c⁻¹ • L, sc (inv_pos.mpr hc) hL, rfl⟩,
          by simp [← h, ← sh hc, smul_smul, hc.ne']⟩,
       fun ⟨_, ⟨L, hL, h⟩, hr⟩ => ⟨c • L, sc hc hL, by rw [← hr, ← h, sh hc]⟩⟩
    unfold distToCO; rw [im]; refine le_antisymm (le_of_forall_pos_le_add fun e he => ?_)
      (le_csInf (ne.image _) (by rintro _ ⟨r, hr, rfl⟩; exact
        mul_le_mul_of_nonneg_left (csInf_le (s1_a W) hr) hc.le))
    obtain ⟨r, hr, rl⟩ := exists_lt_of_csInf_lt ne (lt_add_of_pos_right _ (div_pos he hc))
    have hb : BddBelow ((c * ·) '' (homDist 1 1 W '' ConformalMatrices 1 1)) :=
      ⟨0, by rintro _ ⟨_, ⟨_, -, rfl⟩, rfl⟩; exact mul_nonneg hc.le (Real.sqrt_nonneg _)⟩
    refine (csInf_le hb ⟨r, hr, rfl⟩).trans ?_
    have := mul_lt_mul_of_pos_left rl hc; rw [mul_add, mul_div_cancel₀ e hc.ne'] at this
    exact this.le
  refine ⟨wc A ▸ hnn _, by simpa [wc A, wd A 0] using hz _, ?_, fun _ hc => sm A hc,
    fun a b ha hb => ?_, ?_⟩
  · rw [wc A, wc B, wd A B, abs_sub_le_iff]; exact ⟨hl _ _, (hl _ _).trans_eq (by
      simp only [s1_o]; congr 1; exact sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => by simp only [Matrix.sub_apply]; ring)⟩
  · have bi : (b • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = b⁻¹ • 1 := inv_eq_left_inv
      (by rw [smul_mul_smul_comm, inv_mul_cancel₀ hb.ne', one_smul, Matrix.mul_one])
    have he := distToCO_chart_invariant (G := G) (H := H)
      (by simp [pow_pos ha d] : 0 < (a • (1 : Matrix (Fin d) (Fin d) ℝ)).det)
      (by simp [pow_pos hb d] : 0 < (b • (1 : Matrix (Fin d) (Fin d) ℝ)).det) ((b / a) • A)
    simp only [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul, ← sq, bi, show a * (b / a * b⁻¹) = 1 by field_simp,
      one_smul] at he
    rw [he, sm A (div_pos hb ha)]
  · set W := Q * A * P
    have w0 : W = 0 ↔ A = 0 := ⟨fun h0 => by
      have hm := congrArg (fun M => posDefRpow hH (-(1 / 2)) * M * posDefRpow hG (1 / 2)) h0
      simp only [W, P, Q, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc] at hm
      rwa [(s1_v hG).2.1, Matrix.mul_one, ← Matrix.mul_assoc, (s1_v hH).2.1,
        Matrix.one_mul] at hm, fun h0 => by simp [W, h0]⟩
    rw [wc A, wm A, ← w0]; refine ⟨fun h0 => ?_, ?_⟩
    · choose K km kl using fun n : ℕ => show ∃ K ∈ ConformalMatrices 1 1,
          homDist 1 1 W K < 1 / ((n : ℝ) + 1) by
        obtain ⟨_, ⟨K, hK, rfl⟩, hl⟩ := exists_lt_of_csInf_lt ((s1_e d).image _)
          (by rw [h0]; positivity : distToCO 1 1 W < 1 / ((n : ℝ) + 1))
        exact ⟨K, hK, hl⟩
      have cl : W ∈ closure (ConformalMatrices 1 1 ∪ {0}) :=
        mem_closure_of_tendsto (f := K) (b := atTop)
          (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
            Metric.tendsto_nhds.mpr fun e he => by
              filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)]
                with n hn
              rw [Real.dist_eq, abs_sub_comm]; refine (le_trans ?_ (kl n).le).trans_lt hn
              rw [s1_o, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (s1_i (W - K n) i j))
          (Eventually.of_forall fun n => Or.inl (km n))
      rw [(s1_d hd).closure_eq] at cl; exact cl.symm.imp Set.mem_singleton_iff.mp id
    · rintro (hW | hW)
      · change distToCO 1 1 W = 0; rw [hW]
        exact le_antisymm ((hz 0).trans_eq (by simp [homDist])) (hnn 0)
      · exact le_antisymm ((csInf_le (s1_a W) ⟨W, hW, rfl⟩).trans_eq (by simp [homDist]))
          (hnn W)
private lemma s1_g {d : ℕ} {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
   {G : X → Matrix (Fin d) (Fin d) ℝ} (hG : ∀ x, (G x).PosDef) (hGc : Continuous G) :
   Continuous (fun x => posDefRpow (hG x) (1 / 2)) := by
 refine continuous_iff_continuousAt.mpr fun x => tendsto_of_seq_tendsto fun u hu => ?_
 let S := fun n => posDefRpow (hG (u n)) (1 / 2)
 let B := posDefRpow (hG x) (1 / 2)
 have gu : Tendsto (fun n => G (u n)) atTop (nhds (G x)) := hGc.continuousAt.tendsto.comp hu
 have tr : Tendsto (fun n => (G (u n)).trace) atTop (nhds (G x).trace) :=
   (continuous_finsetSum _ fun i _ =>
     (continuous_apply i).comp (continuous_apply i)).continuousAt.tendsto.comp gu
 set R := Real.sqrt (|(G x).trace| + 1)
 have hR : 0 ≤ R := Real.sqrt_nonneg _
 have ev : ∀ᶠ n in atTop, ∀ i j, S n i j ∈ Set.Icc (-R) R := by
   filter_upwards [tr.eventually (gt_mem_nhds (by linarith [le_abs_self (G x).trace] :
     (G x).trace < |(G x).trace| + 1))] with n hn i j
   have q : S n i j ^ 2 ≤ R ^ 2 := by
     rw [Real.sq_sqrt (by positivity)]; exact (s1_i (S n) i j).trans
       (by rw [s1_m, posDefRpow_transpose, (s1_v (hG (u n))).1]; exact hn.le)
   exact abs_le.mp (by simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hR] using Real.sqrt_le_sqrt q)
 by_contra hn
 have ⟨U, hU, hf⟩ : ∃ U ∈ nhds B, ∃ᶠ n in atTop, S n ∉ U := by
   by_contra h; exact hn (tendsto_iff_forall_eventually_mem.mpr fun U hU =>
     (not_frequently.mp fun hf => h ⟨U, hU, hf⟩).mono fun _ => not_not.mp)
 rw [frequently_atTop] at hf; obtain ⟨N, hN⟩ := eventually_atTop.mp ev
 choose f hg nu using fun k => hf (k + N)
 obtain ⟨F, -, p, pm, lf⟩ := (isCompact_univ_pi fun _ : Fin d =>
   isCompact_univ_pi fun _ : Fin d => isCompact_Icc (a := -R) (b := R)).tendsto_subseq
   (x := fun k i j => S (f k) i j) fun k i _ j _ => hN _ (by have := hg k; omega) i j
 let T := of F
 have te : ∀ i j, Tendsto (fun k => S (f (p k)) i j) atTop (nhds (T i j)) :=
   fun i j => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lf i) j
 have hl : Tendsto (fun k => S (f (p k))) atTop (nhds T) :=
   tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (te i)
 have tp : Tendsto (f ∘ p) atTop atTop := (tendsto_atTop.mpr fun b => eventually_atTop.mpr
   ⟨b, fun k _ => by have := hg k; omega⟩).comp pm.tendsto_atTop
 have tt : T.transpose = T := Matrix.ext fun i j => tendsto_nhds_unique (te j i)
   ((te i j).congr fun _ => (congrFun (congrFun (posDefRpow_transpose _ _) i) j).symm)
 have t2 : T * T = G x := tendsto_nhds_unique (hl.mul hl)
   ((gu.comp tp).congr fun _ => ((s1_v (hG _)).1).symm)
 have hq : ∀ {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) (v : Fin d → ℝ),
     dotProduct v ((posDefRpow hM (1 / 2)).mulVec v) =
       ∑ i, (posDefRpow hM (1 / 4)).mulVec v i ^ 2 := fun hM v => by
   rw [show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num, ← posDefRpow_mul, ← mulVec_mulVec,
     dotProduct_mulVec, ← mulVec_transpose, posDefRpow_transpose]; simp [dotProduct, sq]
 have hp : ∀ v, 0 ≤ dotProduct v (T.mulVec v) := fun v => by
   have l1 : Tendsto (fun k => dotProduct v ((S (f (p k))).mulVec v)) atTop
       (nhds (dotProduct v (T.mulVec v))) := by
     simp only [dotProduct, mulVec]; exact tendsto_finsetSum _ fun i _ =>
       Tendsto.const_mul _ (tendsto_finsetSum _ fun j _ => (te i j).mul_const _)
   exact ge_of_tendsto l1 (Eventually.of_forall fun _ => by
     rw [hq]; exact sum_nonneg fun _ _ => sq_nonneg _)
 have dh : (T - B).IsHermitian := by
   rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, tt, posDefRpow_transpose]
 let Q : Matrix (Fin d) (Fin d) ℝ := dh.eigenvectorUnitary
 have qd : T - B = Q * diagonal dh.eigenvalues * Q.transpose := by
   simpa [Q, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Matrix.mul_assoc] using
     dh.spectral_theorem
 have e0 : dh.eigenvalues = 0 := funext fun i => by
   let w : Fin d → ℝ := fun r => Q r i
   have dw : (T - B).mulVec w = dh.eigenvalues i • w := by
     have h1 : (T - B) * Q = Q * diagonal dh.eigenvalues :=
       calc (T - B) * Q = Q * diagonal dh.eigenvalues * (Q.transpose * Q) := by
             rw [← Matrix.mul_assoc]; exact congrArg (· * Q) qd
         _ = _ := by rw [(s1_h dh).2, Matrix.mul_one]
     ext r; have hr := congrFun (congrFun h1 r) i; rw [mul_diagonal, mul_comm] at hr
     simpa only [mulVec, dotProduct, w, mul_apply, Pi.smul_apply, smul_eq_mul] using hr
   have hz : dh.eigenvalues i * (dotProduct w (T.mulVec w) + dotProduct w (B.mulVec w)) = 0 := by
     have h0 : dotProduct w (((T - B) * T + B * (T - B)).mulVec w) = 0 := by
       rw [sub_mul, mul_sub, sub_add_sub_cancel, t2, show B * B = G x from (s1_v (hG x)).1,
         sub_self, zero_mulVec, dotProduct_zero]
     rwa [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dw, dotProduct_mulVec,
       ← mulVec_transpose, transpose_sub, tt, posDefRpow_transpose, dw, smul_dotProduct,
       mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_add] at h0
   refine (mul_eq_zero.mp hz).resolve_right (add_pos_of_nonneg_of_pos (hp w) ?_).ne'
   rw [hq]; refine s1_y fun h => ?_
   have w0 : w = 0 := by
     simpa [mulVec_mulVec, posDefRpow_mul, posDefRpow_zero] using
       congrArg (posDefRpow (hG x) (-(1 / 4))).mulVec h
   have h1 : ∑ r, w r * w r = 1 := by
     simpa only [w, mul_apply, transpose_apply, one_apply_eq] using
       congrFun (congrFun (s1_h dh).2 i) i
   simp [w0] at h1
 have d0 : diagonal dh.eigenvalues = 0 := by rw [e0]; exact diagonal_zero
 have o : T = B := sub_eq_zero.mp (by rw [qd, d0, Matrix.mul_zero, Matrix.zero_mul])
 rw [o] at hl; obtain ⟨K, hK⟩ := eventually_atTop.mp (hl.eventually hU)
 exact nu (p K) (hK K le_rfl)
private lemma continuous_distToCO_metric {d : ℕ} {X : Type*} [TopologicalSpace X]
   [FirstCountableTopology X] (hd : 1 ≤ d)
   {G H A : X → Matrix (Fin d) (Fin d) ℝ}
   (hG : ∀ x, (G x).PosDef) (hH : ∀ x, (H x).PosDef)
   (hGc : Continuous G) (hHc : Continuous H) (hAc : Continuous A) :
   Continuous (fun x => distToCO (G x) (H x) (A x)) := by
 have sc := s1_g hG hGc
 have si : Continuous (fun x => posDefRpow (hG x) (-(1 / 2))) := by
   have he : (fun x => posDefRpow (hG x) (-(1 / 2))) = fun x =>
       (posDefRpow (hG x) (1 / 2)).det⁻¹ • (posDefRpow (hG x) (1 / 2)).adjugate :=
     funext fun x => by rw [← (s1_v (hG x)).2.2, Matrix.inv_def, Ring.inverse_eq_inv']
   rw [he]; refine (sc.matrix_det.inv₀ fun x => (posDefRpow_det_pos (hG x) _).ne').smul
     (continuous_pi fun _ => continuous_pi fun _ => ?_)
   simp only [adjugate_apply]
   refine Continuous.matrix_det (continuous_pi fun a => continuous_pi fun b => ?_)
   simp only [updateRow_apply]; split_ifs
   · exact continuous_const
   · exact (continuous_apply b).comp ((continuous_apply a).comp sc)
 let W := fun x => posDefRpow (hH x) (1 / 2) * A x * posDefRpow (hG x) (-(1 / 2))
 have wc : Continuous W := ((s1_g hH hHc).mul hAc).mul si
 simp_rw [(s1_B (hG _) (hH _)).2.2]
 refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun e he => ?_
 have dc : Continuous (fun y => homDist 1 1 (W y) (W x)) := by
   simp_rw [s1_o]; exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
     continuous_finsetSum _ fun j _ =>
       (((continuous_apply j).comp ((continuous_apply i).comp (wc.sub continuous_const))).pow 2))
 filter_upwards [dc.continuousAt.tendsto.eventually
   (gt_mem_nhds (by simpa [homDist] using he))] with y hy
 exact ((distToCO_basic_properties hd PosDef.one PosDef.one (W y) (W x)).2.2.1).trans_lt hy
private lemma s1_q {d : ℕ} (k : ℕ) (hk : k ≤ d) (g : Fin k → Fin d → ℝ)
   (hg : ∀ a b : Fin k, (∑ r, g a r * g b r) = if a = b then 1 else 0) :
   ∃ h : Fin d → Fin d → ℝ, (∀ a b : Fin d, (∑ r, h a r * h b r) = if a = b then 1 else 0) ∧
     ∀ (a : Fin k) (r : Fin d), h ⟨a.1, a.2.trans_le hk⟩ r = g a r := by
 rcases eq_or_lt_of_le hk with rfl | hlt
 · exact ⟨g, hg, fun _ _ => rfl⟩
 let p : Fin d → Fin d → ℝ := fun j r => (if r = j then 1 else 0) - ∑ a, g a j * g a r
 have ho : ∀ (j : Fin d) (b : Fin k), ∑ r, p j r * g b r = 0 := fun j b => by
   simp_rw [p, sub_mul, sum_sub_distrib, sum_mul]; rw [sum_comm]
   simp [fun a => show ∑ r, g a j * g a r * g b r = g a j * if a = b then 1 else 0 by
     rw [← hg a b, mul_sum]; exact sum_congr rfl fun _ _ => by ring]
 have hn : ∀ j, ∑ r, p j r ^ 2 = 1 - ∑ a, g a j ^ 2 := fun j => by
   have : ∀ r, p j r ^ 2 = p j r * (if r = j then 1 else 0) - ∑ a, g a j * (p j r * g a r) :=
     fun r => by rw [sq]; conv_lhs => arg 2; dsimp only [p]
                 rw [mul_sub, mul_sum]; congr 1; exact sum_congr rfl fun _ _ => by ring
   simp_rw [this, sum_sub_distrib]; rw [sum_comm]; simp [← mul_sum, ho, p, sq]
 have sp : 0 < ∑ j, ∑ r, p j r ^ 2 := by
   simp_rw [hn, sum_sub_distrib]; rw [sum_comm]
   simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
     fun a => show ∑ j, g a j ^ 2 = 1 by simpa [sq] using hg a a]
   exact sub_pos.mpr (Nat.cast_lt.mpr hlt)
 have ⟨j, hj⟩ : ∃ j, 0 < ∑ r, p j r ^ 2 := by
   by_contra h; exact sp.not_ge (sum_nonpos fun j _ => not_lt.mp fun hp => h ⟨j, hp⟩)
 set s := (Real.sqrt (∑ r, p j r ^ 2))⁻¹
 let g' : Fin (k + 1) → Fin d → ℝ := fun a r => if ha : a.1 < k then g ⟨a.1, ha⟩ r else s * p j r
 have hg' : ∀ a b, (∑ r, g' a r * g' b r) = if a = b then 1 else 0 := fun a b => by
   by_cases ha : a.1 < k <;> by_cases hb : b.1 < k
   · simp [g', dif_pos ha, dif_pos hb, hg ⟨a.1, ha⟩ ⟨b.1, hb⟩, Fin.ext_iff]
   · simp only [g', dif_pos ha, dif_neg hb, if_neg (show a ≠ b from fun h => hb (h ▸ ha)),
       mul_left_comm _ s, ← mul_sum, mul_comm (g _ _), ho, mul_zero]
   · simp only [g', dif_neg ha, dif_pos hb, if_neg (show a ≠ b from fun h => ha (h ▸ hb)),
       mul_assoc, ← mul_sum, ho, mul_zero]
   · simp only [g', dif_neg ha, dif_neg hb, if_pos (Fin.ext (by omega) : a = b)]
     rw [show (∑ r, s * p j r * (s * p j r)) = s ^ 2 * ∑ r, p j r ^ 2 by
       rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring,
       inv_pow, Real.sq_sqrt hj.le, inv_mul_cancel₀ hj.ne']
 obtain ⟨h, hh, he⟩ := s1_q (k + 1) hlt g' hg'
 exact ⟨h, hh, fun a r => by simpa [g', dif_pos a.2] using he ⟨a.1, Nat.lt_succ_of_lt a.2⟩ r⟩
termination_by d - k
private lemma exists_orthogonal_matrix_extending {d : ℕ} (S : Set (Fin d))
   (v : S → Fin d → ℝ)
   (hv : ∀ a b : S, (∑ r : Fin d, v a r * v b r) = if a = b then 1 else 0) :
   ∃ W : Matrix (Fin d) (Fin d) ℝ,
     W.transpose * W = 1 ∧ ∀ i : S, ∀ r : Fin d, W r i.1 = v i r := by
 classical
 let s := S.toFinset
 have hc : s.card ≤ d := s.card_le_univ.trans_eq (Fintype.card_fin d)
 let e : Fin s.card ≃ s := s.equivFin.symm
 let c : Fin sᶜ.card ≃ (sᶜ : Finset (Fin d)) := sᶜ.equivFin.symm
 let g : Fin s.card → Fin d → ℝ := fun a => v ⟨(e a).1, Set.mem_toFinset.mp (e a).2⟩
 obtain ⟨h, ho, hx⟩ := s1_q s.card hc g (fun a b => by
   simpa [g, Subtype.ext_iff] using
     hv ⟨(e a).1, Set.mem_toFinset.mp (e a).2⟩ ⟨(e b).1, Set.mem_toFinset.mp (e b).2⟩)
 have cc : sᶜ.card = d - s.card := by rw [card_compl, Fintype.card_fin]
 let f : Fin d → Fin d := fun j => if m : j ∈ s then
   ⟨(e.symm ⟨j, m⟩).1, (e.symm ⟨j, m⟩).2.trans_le hc⟩ else
   ⟨s.card + (c.symm ⟨j, mem_compl.mpr m⟩).1,
     by have := (c.symm ⟨j, mem_compl.mpr m⟩).2; omega⟩
 have hi : Function.Injective f := fun a b ab => by
   have w := congrArg Fin.val ab
   by_cases h1 : a ∈ s <;> by_cases h2 : b ∈ s <;> simp only [f, h1, h2, ↓reduceDIte] at w
   · exact congrArg Subtype.val (e.symm.injective (Fin.ext w))
   · have := (e.symm ⟨a, h1⟩).2; omega
   · have := (e.symm ⟨b, h2⟩).2; omega
   · exact congrArg Subtype.val (c.symm.injective (Fin.ext (Nat.add_left_cancel w)))
 refine ⟨of fun r j => h (f j) r, Matrix.ext fun a b => by
   simp [mul_apply, one_apply, ho, hi.eq_iff], fun i r => ?_⟩
 have m : i.1 ∈ s := Set.mem_toFinset.mpr i.2; simp [f, dif_pos m, hx, g]
private lemma s1_s {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℝ}
   (hP : P.transpose * P = 1) (hQ : Q.transpose * Q = 1) :
   (P * Q).transpose * (P * Q) = 1 := by
 rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P.transpose, hP, Matrix.one_mul, hQ]
private lemma s1_p {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.transpose * Q = 1) :
   Q.det = 1 ∨ Q.det = -1 :=
 sq_eq_one_iff.mp (by simpa [det_mul, ← sq] using congrArg det hQ)
private lemma s1_r {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
   (hQ : Q.transpose * Q = 1) (i : Fin d) : Q i i ≤ 1 := by
 have h : ∑ k, Q k i ^ 2 = 1 := by simpa [mul_apply, sq] using congrFun (congrFun hQ i) i
 nlinarith [single_le_sum (fun k _ => sq_nonneg (Q k i)) (mem_univ i)]
private lemma s1_t {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
   (hQ : Q.transpose * Q = 1) (hd : Q.det = -1) : Q.trace ≤ (d : ℝ) - 2 := by
 have d1 : (1 + Q).det = -(1 + Q).det := by
   conv_lhs => rw [← det_transpose, transpose_add, transpose_one,
     show 1 + Q.transpose = Q.transpose * (1 + Q) by rw [mul_add, Matrix.mul_one, hQ, add_comm]]
   rw [det_mul, det_transpose, hd, neg_one_mul]
 obtain ⟨v, hv, v0⟩ := exists_mulVec_eq_zero_iff.mpr (by linarith : (1 + Q).det = 0)
 have vs := s1_y hv; set r := (Real.sqrt (∑ i, v i ^ 2))⁻¹; let u := r • v
 have hu : ∑ i, u i * u i = 1 := by
   rw [show (∑ i, u i * u i) = r ^ 2 * ∑ i, v i ^ 2 by
     rw [mul_sum]; exact sum_congr rfl fun _ _ => by dsimp [u]; ring,
     inv_pow, Real.sq_sqrt vs.le, inv_mul_cancel₀ vs.ne']
 have qu : Q.mulVec u = -u := by
   simp [u, mulVec_smul, eq_neg_of_add_eq_zero_right (by simpa [add_mulVec] using v0)]
 let P := vecMulVec u u
 have pt : P.transpose = P := Matrix.ext fun _ _ => mul_comm _ _
 have p2 : P * P = P := Matrix.ext fun i j => by
   have : (∑ k, u i * u k * (u k * u j)) = u i * (∑ k, u k * u k) * u j := by
     simp only [mul_sum, sum_mul, mul_assoc]
   simp [P, mul_apply, vecMulVec_apply, this, hu]
 have hR : (1 - (2 : ℝ) • P).transpose * (1 - (2 : ℝ) • P) = 1 := by
   rw [transpose_sub, transpose_one, transpose_smul, pt, sub_mul, Matrix.one_mul, mul_sub,
     Matrix.mul_one, smul_mul_smul_comm, p2]
   ext; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
 have le : ((1 - (2 : ℝ) • P) * Q).trace ≤ (d : ℝ) := by
   simpa [trace] using sum_le_sum fun i (_ : i ∈ univ) => s1_r (s1_s hR hQ) i
 have tp : (P * Q).trace = -1 := by
   simp only [trace, Matrix.diag, mul_apply, P, vecMulVec_apply]; rw [sum_comm]
   simp [fun k => show ∑ i, u i * u k * Q k i = u k * Q.mulVec u k by
     simp only [mulVec, dotProduct, mul_sum]; exact sum_congr rfl fun _ _ => by ring, qu, hu]
 rw [sub_mul, Matrix.one_mul, smul_mul, trace_sub, trace_smul, tp, smul_eq_mul] at le; linarith
private def s1_j {d : ℕ} (k : Fin d) : Matrix (Fin d) (Fin d) ℝ :=
 diagonal fun i => if i = k then -1 else 1
private lemma s1_l {d : ℕ} (k : Fin d) : (s1_j k).transpose = s1_j k ∧ s1_j k * s1_j k = 1 ∧
     (s1_j k).transpose * s1_j k = 1 ∧ (s1_j k).det = -1 := by
 have ht : (s1_j k).transpose = s1_j k := diagonal_transpose _
 have h2 : s1_j k * s1_j k = 1 := by
   rw [s1_j, diagonal_mul_diagonal, ← diagonal_one]
   exact congrArg diagonal (funext fun i => by by_cases h : i = k <;> simp [h])
 refine ⟨ht, h2, ht.symm ▸ h2, ?_⟩
 rw [s1_j, det_diagonal, ← mul_prod_erase _ _ (mem_univ k),
   prod_eq_one fun x hx => if_neg (ne_of_mem_erase hx)]
 simp
private noncomputable def s1_x {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) : ℝ :=
 (@ite ℝ (i.1 + 1 = d ∧ A.det < 0) (Classical.propDecidable _) (-1) 1) * singularValues A i
private lemma s1_z {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
   s1_x A i ^ 2 = singularValues A i ^ 2 := by
 by_cases h : i.1 + 1 = d ∧ A.det < 0 <;> simp [s1_x, h]
private lemma s1_w {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : Antitone (singularValues A) :=
 fun _ _ h => Real.sqrt_le_sqrt
   ((posSemidef_conjTranspose_mul_self A).1.eigenvalues₀_antitone (Fin.le_def.mpr h))
private lemma s1_A {d : ℕ} (hd : 1 ≤ d) (A : Matrix (Fin d) (Fin d) ℝ) :
   ∃ U V : Matrix (Fin d) (Fin d) ℝ,
     U.transpose * U = 1 ∧ U.det = 1 ∧ V.transpose * V = 1 ∧ V.det = 1 ∧
     A = U * diagonal (s1_x A) * V.transpose := by
 set y := singularValues A
 let hS := (posSemidef_conjTranspose_mul_self A).1
 let E : Matrix (Fin d) (Fin d) ℝ := hS.eigenvectorUnitary
 let b : Fin d ≃ Fin d := (Fin.castOrderIso (Fintype.card_fin d).symm).toEquiv.trans
   (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))))
 let W := of fun r c => E r (b c)
 have vo : W.transpose * W = 1 := Matrix.ext fun i j => by
   simpa [W, E, mul_apply, one_apply, b.injective.eq_iff] using
     congrFun (congrFun (s1_h hS).2 (b i)) (b j)
 have vs : W.transpose * (A.transpose * A) * W = diagonal fun i => y i ^ 2 := by
   have sp : A.transpose * A = E * diagonal hS.eigenvalues * E.transpose := by
     simpa [E, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Matrix.mul_assoc] using
       hS.spectral_theorem
   have ed : E.transpose * (A.transpose * A) * E = diagonal hS.eigenvalues := by
     rw [sp]; simp only [Matrix.mul_assoc]
     rw [(s1_h hS).2, Matrix.mul_one, ← Matrix.mul_assoc, (s1_h hS).2, Matrix.one_mul]
   have ev : ∀ i, hS.eigenvalues (b i) = y i ^ 2 := fun i => by
     have nn := (posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg (b i)
     have he : hS.eigenvalues (b i) = hS.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm i) :=
       congrArg hS.eigenvalues₀ (Equiv.symm_apply_apply _ _)
     rw [he] at nn ⊢; exact (Real.sq_sqrt nn).symm
   ext i j; rw [show (W.transpose * (A.transpose * A) * W) i j =
     (E.transpose * (A.transpose * A) * E) (b i) (b j) by simp [W, mul_apply], ed]
   by_cases h : i = j
   · subst h; simp only [diagonal_apply_eq, ev]
   · simp [h, b.injective.ne h]
 let l : Fin d := ⟨d - 1, by omega⟩; obtain ⟨-, j2, jo, jd⟩ := s1_l l
 let V := if W.det = 1 then W else W * s1_j l
 have M : V.transpose * V = 1 := by dsimp only [V]; split_ifs <;> [exact vo; exact s1_s vo jo]
 have N : V.det = 1 := by
   rcases s1_p vo with h | h
   · simp [V, h]
   · rw [show V = W * s1_j l from if_neg (by linarith), det_mul, h, jd]; norm_num
 have O : (A * V).transpose * (A * V) = diagonal fun i => y i ^ 2 := by
   simp only [transpose_mul, Matrix.mul_assoc]; dsimp only [V]; split_ifs
   · simpa only [Matrix.mul_assoc] using vs
   · calc (W * s1_j l).transpose * (A.transpose * (A * (W * s1_j l)))
         = (s1_j l).transpose * (W.transpose * (A.transpose * A) * W) * s1_j l := by
           simp only [transpose_mul, Matrix.mul_assoc]
       _ = _ := by
           rw [vs, s1_j, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
           exact congrArg diagonal (funext fun i => by by_cases hi : i = l <;> simp [hi])
 let w : {i | 0 < y i} → Fin d → ℝ := fun i r => (y i.1)⁻¹ * (A * V) r i.1
 obtain ⟨K, uo, ux⟩ := exists_orthogonal_matrix_extending _ w (fun ⟨i, hi⟩ ⟨j, hj⟩ => by
   have d1 : (∑ r, (A * V) r i * (A * V) r j) = (diagonal fun k => y k ^ 2) i j := by
     simpa only [mul_apply, transpose_apply] using congrFun (congrFun O i) j
   have hs : (∑ r, w ⟨i, hi⟩ r * w ⟨j, hj⟩ r) =
       (y i)⁻¹ * (y j)⁻¹ * ∑ r, (A * V) r i * (A * V) r j := by
     rw [mul_sum]; exact sum_congr rfl fun _ _ => by dsimp [w]; ring
   rw [hs, d1]; simp only [Subtype.mk.injEq]; by_cases h : i = j
   · subst h; have : y i ≠ 0 := hi.ne'; simp only [↓reduceIte, diagonal_apply_eq]; field_simp
   · simp [h])
 have av : A * V = K * diagonal y := Matrix.ext fun r j => by
   rw [mul_diagonal]; rcases eq_or_lt_of_le (Real.sqrt_nonneg _ : 0 ≤ y j) with h0 | hp
   · have z : y j = 0 := h0.symm
     have hj : ∑ k, (A * V) k j ^ 2 = 0 := by
       simpa only [mul_apply, transpose_apply, ← sq, diagonal_apply_eq, z, ne_eq,
         OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using congrFun (congrFun O j) j
     rw [sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hj r
       (mem_univ r)), z, mul_zero]
   · have z : y j ≠ 0 := hp.ne'
     rw [ux ⟨j, hp⟩ r]; dsimp only [w]; rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ z, one_mul]
 have af : A = K * diagonal y * V.transpose := by
   rw [← av, Matrix.mul_assoc, mul_eq_one_comm.mpr M, Matrix.mul_one]
 rcases s1_p uo with h1 | h1
 · have nn : ¬ A.det < 0 := not_lt.mpr (by
     rw [af, det_mul, det_mul, det_transpose, h1, N, one_mul, mul_one, det_diagonal]
     exact prod_nonneg fun _ _ => Real.sqrt_nonneg _)
   exact ⟨K, V, uo, h1, M, N, af.trans
     (by congr 2; exact congrArg diagonal (funext fun i => by simp [s1_x, y, nn]))⟩
 · refine ⟨K * s1_j l, V, s1_s uo jo, by simp [det_mul, h1, jd], M, N, ?_⟩
   have j3 : s1_j l * diagonal y = diagonal (s1_x A) := by
     rw [s1_j, diagonal_mul_diagonal]; refine congrArg diagonal (funext fun i => ?_)
     by_cases h : i = l
     · subst h; rcases eq_or_lt_of_le (Real.sqrt_nonneg _ : 0 ≤ y l) with h0 | hp
       · have z : y l = 0 := h0.symm; simp [s1_x, y, z]
       · have hn : A.det < 0 := by
           rw [af, det_mul, det_mul, det_transpose, h1, N, det_diagonal]
           have pr : 0 < ∏ k : Fin d, y k := prod_pos fun k _ =>
             hp.trans_le (s1_w A (show k ≤ l from Fin.le_def.mpr (by dsimp [l]; omega)))
           linarith
         simp [s1_x, y, show l.1 + 1 = d by dsimp [l]; omega, hn]
     · simp [s1_x, y, h, show i.1 + 1 ≠ d from fun hc => h (Fin.ext (by dsimp [l]; omega))]
   calc A = K * (s1_j l * s1_j l) * diagonal y * V.transpose := by
         rw [j2, Matrix.mul_one, af]
     _ = K * s1_j l * (s1_j l * diagonal y) * V.transpose := by simp only [Matrix.mul_assoc]
     _ = _ := by rw [j3]
/-- Exact signed-SVD formula for the squared Euclidean conformal distance `dist(A, CO_d)^2` for
every dimension `d ≥ 2` and every real `d × d` matrix `A` (including `det A ≤ 0`). -/
theorem distToCO_euclidean_sq_eq_signed_svd {d : ℕ} (hd : 2 ≤ d)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ signedSingularTrace A ∧
      distToCO 1 1 A ^ 2 =
        (∑ i : Fin d, ∑ j : Fin d, A i j ^ 2) - signedSingularTrace A ^ 2 / (d : ℝ) ∧
      (∑ i : Fin d, ∑ j : Fin d, A i j ^ 2) = ∑ i : Fin d, singularValues A i ^ 2 := by
  set y := singularValues A; set z := s1_x A
  have dp : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have nn : ∀ i, 0 ≤ y i := fun _ => Real.sqrt_nonneg _
  let a : Fin d := ⟨0, by omega⟩; let l : Fin d := ⟨d - 1, by omega⟩
  have hL : l.1 + 1 = d := by dsimp [l]; omega
  have nL : ∀ x ∈ univ.erase l, ¬ x.1 + 1 = d := fun x hx h =>
    ne_of_mem_erase hx (Fin.ext (by dsimp [l]; omega))
  have mn : 0 ≤ signedSingularTrace A := by
    change 0 ≤ ∑ i, z i; by_cases hn : A.det < 0
    · have m0 : a ∈ univ.erase l := mem_erase.mpr
        ⟨fun h => by have := congrArg Fin.val h; dsimp [a, l] at this; omega, mem_univ _⟩
      rw [← add_sum_erase _ _ (mem_univ l), ← add_sum_erase _ _ m0]
      have hr : 0 ≤ ∑ x ∈ (univ.erase l).erase a, z x := sum_nonneg fun x hx => by
        simp only [z, s1_x, nL x (mem_of_mem_erase hx), false_and, ↓reduceIte, one_mul]
        exact nn x
      have h1 : z l = -y l := by simp [z, s1_x, y, hL, hn]
      have h2 : z a = y a := by simp [z, s1_x, y, nL a m0]
      linarith [s1_w A (Fin.le_def.mpr (Nat.zero_le l.1) : a ≤ l)]
    · exact sum_nonneg fun i _ => by
        simp only [z, s1_x, hn, and_false, ↓reduceIte, one_mul]; exact nn i
  obtain ⟨U, V, uo, ud, vo, vd, ae⟩ := s1_A (by omega) A
  have fe : (∑ i, ∑ j, A i j ^ 2) = ∑ i, y i ^ 2 := by
    rw [s1_m]; conv_lhs => rw [ae]
    simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.transpose, uo, Matrix.one_mul, trace_mul_comm V, Matrix.mul_assoc,
      Matrix.mul_assoc, vo, Matrix.mul_one, diagonal_mul_diagonal, trace_diagonal]
    exact sum_congr rfl fun i _ => by rw [← sq, s1_z]
  have tl : ∀ R : Matrix (Fin d) (Fin d) ℝ, 0 < R.det → R.transpose * R = 1 →
      (A.transpose * R).trace ≤ signedSingularTrace A := fun R rd ro => by
    let Q := U.transpose * R * V
    have qo : Q.transpose * Q = 1 := s1_s (s1_s (mul_eq_one_comm.mpr uo) ro) vo
    have qd : Q.det = 1 := by
      simp [Q, det_mul, ud, vd, (s1_p ro).resolve_right (by linarith)]
    rw [show (A.transpose * R).trace = ∑ i, z i * Q i i by
      rw [ae]; simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
      rw [trace_mul_comm V]; simp [Q, z, trace, Matrix.diag, Matrix.mul_assoc]]
    by_cases hn : A.det < 0
    · obtain ⟨-, -, jo, jd⟩ := s1_l l
      have jq : (∑ x ∈ univ.erase l, Q x x) - Q l l ≤ (d : ℝ) - 2 := by
        have le := s1_t (s1_s jo qo) (by rw [det_mul, jd, qd, mul_one])
        simp only [trace, Matrix.diag, s1_j, diagonal_mul] at le
        rw [← add_sum_erase _ _ (mem_univ l), sum_congr rfl fun x hx =>
          show (if x = l then (-1 : ℝ) else 1) * Q x x = Q x x by simp [ne_of_mem_erase hx]] at le
        simp only [↓reduceIte, neg_one_mul] at le; linarith
      have hc : ((univ.erase l).card : ℝ) = (d : ℝ) - 1 := by
        rw [card_erase_of_mem (mem_univ l), card_fin, Nat.cast_sub (by omega), Nat.cast_one]
      have d1 : (∑ i, z i * Q i i) - signedSingularTrace A =
          (∑ x ∈ univ.erase l, (y x - y l) * (Q x x - 1)) +
          y l * ((∑ x ∈ univ.erase l, Q x x) - Q l l - (d - 2)) := by
        change (∑ i, z i * Q i i) - ∑ i, z i = _
        rw [← add_sum_erase _ _ (mem_univ l), ← add_sum_erase _ z (mem_univ l),
          sum_congr rfl fun x hx => show z x * Q x x = y x * Q x x by
            simp [z, s1_x, y, nL x hx],
          sum_congr rfl fun x hx => show z x = y x by simp [z, s1_x, y, nL x hx]]
        simp only [z, s1_x, y, hL, hn, and_self, ↓reduceIte, neg_one_mul, sub_mul, mul_sub,
          sum_sub_distrib, ← mul_sum, mul_one, sum_const, nsmul_eq_mul, hc]; ring
      have hs : ∑ x ∈ univ.erase l, (y x - y l) * (Q x x - 1) ≤ 0 :=
        sum_nonpos fun x _ => mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (s1_w A (Fin.le_def.mpr (by dsimp [l]; omega))))
          (sub_nonpos.mpr (s1_r qo x))
      linarith [mul_nonpos_of_nonneg_of_nonpos (nn l) (sub_nonpos.mpr jq)]
    · exact sum_le_sum fun i _ => by
        simpa [z, s1_x, hn] using mul_le_of_le_one_right (nn i) (s1_r qo i)
  set F := ∑ i, ∑ j, A i j ^ 2; set M := signedSingularTrace A; let R := U * V.transpose
  have ro : R.transpose * R = 1 := s1_s uo (mul_eq_one_comm.mpr vo)
  have rm : ∀ {c : ℝ}, 0 < c → c • R ∈ ConformalMatrices 1 1 := fun {c} hc =>
    (s1_c _).mpr ⟨c, hc, R, by simp [R, det_mul, ud, vd], ro, rfl⟩
  have rt : (A.transpose * R).trace = M := by
    conv_lhs => rw [ae]
    simp only [R, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.transpose, uo, Matrix.one_mul, trace_mul_comm V, Matrix.mul_assoc, vo,
      Matrix.mul_one, trace_diagonal]; rfl
  have hx : ∀ (c : ℝ) {K : Matrix (Fin d) (Fin d) ℝ}, K.transpose * K = 1 →
      homDist 1 1 A (c • K) ^ 2 = F - 2 * c * (A.transpose * K).trace + d * c ^ 2 :=
    fun c {K} ko => by
      rw [s1_o, Real.sq_sqrt (s1_k _), s1_m, transpose_sub, transpose_smul, sub_mul, mul_sub,
        mul_sub]
      simp only [trace_sub, Matrix.mul_smul, Matrix.smul_mul, smul_smul, trace_smul, smul_eq_mul,
        ko, trace_one, Fintype.card_fin, ← s1_m]
      rw [← trace_transpose (K.transpose * A), transpose_mul, transpose_transpose]; ring
  have s0 : homDist 1 1 A ((M / d) • R) ^ 2 = F - M ^ 2 / d := by
    rw [hx _ ro, rt]; field_simp; ring
  suffices distToCO 1 1 A = Real.sqrt (F - M ^ 2 / d) from
    ⟨mn, by rw [this, Real.sq_sqrt (s0 ▸ sq_nonneg _)], fe⟩
  refine le_antisymm ?_ (le_csInf ((s1_e d).image _) ?_)
  · rcases eq_or_lt_of_le mn with hM | mp
    · refine le_of_forall_pos_le_add fun e he => ?_
      set c := e / Real.sqrt d
      refine (csInf_le (s1_a A) ⟨c • R, rm (div_pos he (Real.sqrt_pos.mpr dp)), rfl⟩).trans ?_
      have q : homDist 1 1 A (c • R) ^ 2 ≤ (Real.sqrt F + e) ^ 2 := by
        rw [hx c ro, rt, ← hM, add_sq, Real.sq_sqrt (s1_k A)]
        have : (d : ℝ) * c ^ 2 = e ^ 2 := by
          rw [div_pow, Real.sq_sqrt dp.le, mul_div_cancel₀ _ dp.ne']
        nlinarith [Real.sqrt_nonneg F]
      simpa [← hM] using le_of_sq_le_sq q (by positivity)
    · refine (csInf_le (s1_a A) ⟨(M / d) • R, rm (div_pos mp dp), rfl⟩).trans_eq ?_
      have d0 : 0 ≤ homDist 1 1 A ((M / d) • R) := Real.sqrt_nonneg _; rw [← Real.sqrt_sq d0, s0]
  · rintro _ ⟨L, hL, rfl⟩; obtain ⟨c, hc, K, kd, ko, rfl⟩ := (s1_c L).mp hL
    have d0 : 0 ≤ homDist 1 1 A (c • K) := Real.sqrt_nonneg _
    rw [← Real.sqrt_sq d0]; refine Real.sqrt_le_sqrt ?_
    have : F - 2 * c * M + d * c ^ 2 - (F - M ^ 2 / d) = d * (c - M / d) ^ 2 := by
      field_simp; ring
    nlinarith [hx c ko, tl K kd ko, mul_nonneg dp.le (sq_nonneg (c - M / d))]

/-- Exact closed-form planar conformal distance formula and global convexity of
`A ↦ dist(A, CO_2)^p` on `M_2(ℝ)` for every exponent `p ≥ 1`. -/
theorem distToCO_fin_two_sq_and_convex (A : Matrix (Fin 2) (Fin 2) ℝ) :
    distToCO 1 1 A = Real.sqrt (((A 0 0 - A 1 1) ^ 2 + (A 0 1 + A 1 0) ^ 2) / 2) ∧
      distToCO 1 1 A ^ 2 = ((A 0 0 - A 1 1) ^ 2 + (A 0 1 + A 1 0) ^ 2) / 2 ∧
      distToCO 1 1 A ^ 2 = ((∑ i : Fin 2, ∑ j : Fin 2, A i j ^ 2) - 2 * A.det) / 2 ∧
      ∀ p : ℝ, 1 ≤ p →
        ConvexOn ℝ Set.univ (fun B : Matrix (Fin 2) (Fin 2) ℝ => distToCO 1 1 B ^ p) := by
  have hd : ∀ B : Matrix (Fin 2) (Fin 2) ℝ,
      distToCO 1 1 B ^ 2 = ((∑ i, ∑ j, B i j ^ 2) - 2 * B.det) / 2 := fun B => by
    obtain ⟨U, V, -, ud, -, vd, hB⟩ := s1_A (by omega) B
    have bd : B.det = s1_x B 0 * s1_x B 1 := by
      conv_lhs => rw [hB]
      rw [det_mul, det_mul, det_transpose, ud, vd, one_mul, mul_one, det_diagonal,
        Fin.prod_univ_two]
    obtain ⟨-, h1, h2⟩ := distToCO_euclidean_sq_eq_signed_svd (by omega) B
    rw [show signedSingularTrace B = s1_x B 0 + s1_x B 1 from Fin.sum_univ_two _,
      Nat.cast_ofNat] at h1
    conv_rhs at h2 => rw [Fin.sum_univ_two, ← s1_z B 0, ← s1_z B 1]
    linarith
  have sq : ∀ B : Matrix (Fin 2) (Fin 2) ℝ,
      distToCO 1 1 B ^ 2 = ((B 0 0 - B 1 1) ^ 2 + (B 0 1 + B 1 0) ^ 2) / 2 := fun B => by
    rw [hd B, det_fin_two]; simp only [Fin.sum_univ_two, Fin.isValue]; ring
  have nn : ∀ B : Matrix (Fin 2) (Fin 2) ℝ, 0 ≤ distToCO 1 1 B := fun B =>
    (distToCO_basic_properties (by omega) PosDef.one PosDef.one B 0).1
  refine ⟨by rw [← Real.sqrt_sq (nn A), sq A], sq A, hd A,
    fun p hp => ⟨convex_univ, fun X _ Y _ a b ha hb ab => ?_⟩⟩
  have h1 : distToCO 1 1 (a • X + b • Y) ≤ a * distToCO 1 1 X + b * distToCO 1 1 Y := by
    refine le_of_sq_le_sq ?_ (add_nonneg (mul_nonneg ha (nn X)) (mul_nonneg hb (nn Y)))
    set u1 := X 0 0 - X 1 1; set u2 := X 0 1 + X 1 0
    set v1 := Y 0 0 - Y 1 1; set v2 := Y 0 1 + Y 1 0
    have cs : (u1 * v1 + u2 * v2) / 2 ≤ distToCO 1 1 X * distToCO 1 1 Y := le_of_sq_le_sq
      (by rw [mul_pow, sq X, sq Y]; nlinarith [sq_nonneg (u1 * v2 - u2 * v1)])
      (mul_nonneg (nn X) (nn Y))
    rw [show distToCO 1 1 (a • X + b • Y) ^ 2 = a ^ 2 * distToCO 1 1 X ^ 2 +
      b ^ 2 * distToCO 1 1 Y ^ 2 + 2 * (a * b) * ((u1 * v1 + u2 * v2) / 2) by
        simp only [sq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, u1, u2, v1, v2]; ring,
      add_sq, mul_pow, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left cs (mul_nonneg ha hb)]
  exact (Real.rpow_le_rpow (nn _) h1 (by linarith)).trans
    ((convexOn_rpow hp).2 (nn X) (nn Y) ha hb ab)
private lemma uniqueDiffOn_halfSpace (d : ℕ) : UniqueDiffOn ℝ (HalfSpace d) := by
 have hU : {x : Fin d → ℝ | ∀ i, i.1 = 0 → 0 < x i} ⊆ interior (HalfSpace d) := by
   refine interior_maximal (fun x hx i hi => (hx i hi).le) ?_
   rcases Nat.eq_zero_or_pos d with rfl | hd
   · convert isOpen_univ; ext; simp
   · rw [show {x : Fin d → ℝ | ∀ i, i.1 = 0 → 0 < x i} = {x | 0 < x ⟨0, hd⟩} from Set.ext fun x =>
       ⟨fun h => h ⟨0, hd⟩ rfl, fun h i hi => by rwa [show i = ⟨0, hd⟩ from Fin.ext hi]⟩]
     exact isOpen_lt continuous_const (continuous_apply _)
 exact uniqueDiffOn_convex (fun x hx y hy a b ha hb _ i hi =>
   add_nonneg (mul_nonneg ha (hx i hi)) (mul_nonneg hb (hy i hi)))
   ⟨fun _ => 1, hU fun _ _ => zero_lt_one⟩
private lemma s1_u {d : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
   (e₁ : OpenPartialHomeomorph M (HalfSpace d)) (e₂ : OpenPartialHomeomorph N (HalfSpace d))
   (f : M → N) {x : M} (hx : x ∈ e₁.source) : chartRep e₁ e₂ f (e₁ x).1 = (e₂ (f x)).1 := by
 rw [chartRep, dif_pos (e₁ x).2, Subtype.coe_eta, e₁.left_inv hx]
private lemma s1_f {d : ℕ} {M N P : Type}
   [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
   (e₁ : OpenPartialHomeomorph M (HalfSpace d)) (e₂ : OpenPartialHomeomorph N (HalfSpace d))
   (e₃ : OpenPartialHomeomorph P (HalfSpace d)) {f : M → N} {g : N → P} {x : M}
   (hf : ContinuousAt f x) (hx₁ : x ∈ e₁.source) (hx₂ : f x ∈ e₂.source) :
   chartRep e₁ e₃ (g ∘ f) =ᶠ[nhdsWithin (e₁ x).1 (HalfSpace d)]
     chartRep e₂ e₃ g ∘ chartRep e₁ e₂ f := by
 have hW : e₁.target ∩ e₁.symm ⁻¹' (f ⁻¹' e₂.source) ∈ nhds (e₁ x) :=
   inter_mem (e₁.open_target.mem_nhds (e₁.map_source hx₁))
     ((ContinuousAt.comp (by rwa [e₁.left_inv hx₁])
       (e₁.continuousAt_symm (e₁.map_source hx₁))).preimage_mem_nhds
       (e₂.open_source.mem_nhds (by simpa [e₁.left_inv hx₁] using hx₂)))
 rw [nhds_subtype_eq_comap] at hW; obtain ⟨U, hU, hUs⟩ := hW
 refine eventually_of_mem (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hU)) fun u ⟨hu, h⟩ =>
   ?_
 have h2 : f (e₁.symm ⟨u, hu⟩) ∈ e₂.source := (hUs (show (⟨u, hu⟩ : HalfSpace d).1 ∈ U from h)).2
 simp only [Function.comp_apply]
 rw [show chartRep e₁ e₂ f u = (e₂ (f (e₁.symm ⟨u, hu⟩))).1 from dif_pos hu,
   show chartRep e₁ e₃ (g ∘ f) u = _ from dif_pos hu, chartRep, dif_pos (e₂ _).2,
   Subtype.coe_eta, e₂.left_inv h2]; rfl
private lemma localJacobian_comp {d : ℕ} {M N P : Type}
   [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
   (e₁ : OpenPartialHomeomorph M (HalfSpace d)) (e₂ : OpenPartialHomeomorph N (HalfSpace d))
   (e₃ : OpenPartialHomeomorph P (HalfSpace d)) {f : M → N} {g : N → P} {x : M}
   (hf_cont : ContinuousAt f x) (hx₁ : x ∈ e₁.source) (hx₂ : f x ∈ e₂.source)
   (hf_diff : DifferentiableWithinAt ℝ (chartRep e₁ e₂ f) (HalfSpace d) (e₁ x).1)
   (hg_diff : DifferentiableWithinAt ℝ (chartRep e₂ e₃ g) (HalfSpace d) (e₂ (f x)).1) :
   localJacobian e₁ e₃ (g ∘ f) x =
     localJacobian e₂ e₃ g (f x) * localJacobian e₁ e₂ f x := by
 have hp := s1_u e₁ e₂ f hx₁
 unfold localJacobian; rw [(s1_f e₁ e₂ e₃ hf_cont hx₁ hx₂).fderivWithin_eq
     (by simp [hp, s1_u e₁ e₃ (g ∘ f) hx₁, s1_u e₂ e₃ g hx₂]),
   ← hp, fderivWithin_comp (e₁ x).1 (by rwa [hp]) hf_diff
     (fun u hu => by rw [chartRep, dif_pos hu]; exact (e₂ _).2)
     (uniqueDiffOn_halfSpace d _ (e₁ x).2)]
 exact LinearMap.toMatrix'_comp _ _
/-- Chart independence of `pointwiseDistortion` and exact local characterization of vanishing
distortion for smooth maps between oriented Riemannian manifolds with boundary. -/
theorem pointwiseDistortion_eq_chart {d : ℕ} {M N : Type}
    [TopologicalSpace M] [MeasurableSpace M] [TopologicalSpace N] [MeasurableSpace N]
    (gM : OrientedRiemannianStructure d M) (gN : OrientedRiemannianStructure d N)
    {f : M → N} {x : M} (hf : ContinuousAt f x)
    {e₁ : OpenPartialHomeomorph M (HalfSpace d)} {e₂ : OpenPartialHomeomorph N (HalfSpace d)}
    (he₁ : e₁ ∈ gM.charts) (hx₁ : x ∈ e₁.source)
    (he₂ : e₂ ∈ gN.charts) (hx₂ : f x ∈ e₂.source)
    (hdiff : DifferentiableWithinAt ℝ (chartRep e₁ e₂ f) (HalfSpace d) (e₁ x).1) :
    pointwiseDistortion gM gN f x =
      distToCO (gM.metric e₁ (e₁ x).1) (gN.metric e₂ (e₂ (f x)).1) (localJacobian e₁ e₂ f x) := by
  unfold pointwiseDistortion
  set c1 := Classical.choose (gM.cover x); set c2 := Classical.choose (gN.cover (f x))
  obtain ⟨h1, x1⟩ := Classical.choose_spec (gM.cover x)
  obtain ⟨h2, x2⟩ := Classical.choose_spec (gN.cover (f x))
  have t1 := gM.smooth_transition e₁ he₁ c1 h1 x ⟨hx₁, x1⟩
  have d1 := (gM.smooth_transition c1 h1 e₁ he₁ x ⟨x1, hx₁⟩).1.differentiableWithinAt (by simp)
  have t2 := gN.smooth_transition e₂ he₂ c2 h2 (f x) ⟨hx₂, x2⟩
  have hp := s1_u c1 e₁ id x1
  have dm : DifferentiableWithinAt ℝ (chartRep c1 e₂ f) (HalfSpace d) (c1 x).1 :=
    (DifferentiableWithinAt.comp (c1 x).1 (by rwa [hp]) d1 fun u hu => by
      rw [chartRep, dif_pos hu]; exact (e₁ _).2).congr_of_eventuallyEq
      (s1_f c1 e₁ e₂ continuousAt_id x1 hx₁)
      (by simp [hp, s1_u c1 e₂ f x1, s1_u e₁ e₂ f hx₁])
  have id1 : localJacobian c1 c1 id x = 1 := by
    have hW := c1.open_target.mem_nhds (c1.map_source x1)
    rw [nhds_subtype_eq_comap] at hW; obtain ⟨U, hU, us⟩ := hW
    have eq1 : chartRep c1 c1 id =ᶠ[nhdsWithin (c1 x).1 (HalfSpace d)] id :=
      eventually_of_mem (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hU)) fun u ⟨hu, h⟩ => by
        rw [chartRep, dif_pos hu, id_eq, c1.right_inv (us (show (⟨u, hu⟩ : HalfSpace d).1 ∈ U
          from h))]; rfl
    unfold localJacobian; rw [eq1.fderivWithin_eq (by simp [s1_u c1 c1 id x1]),
      fderivWithin_id (uniqueDiffOn_halfSpace d _ (c1 x).2)]
    exact LinearMap.toMatrix'_id
  have j1 : localJacobian c1 e₁ id x * localJacobian e₁ c1 id x = 1 := mul_eq_one_comm.mp
    (by simpa [id1] using (localJacobian_comp c1 e₁ c1 continuousAt_id x1 hx₁ d1
      (t1.1.differentiableWithinAt (by simp))).symm)
  have hJ : localJacobian e₁ e₂ f x =
      (localJacobian e₂ c2 id (f x))⁻¹ * localJacobian c1 c2 f x * localJacobian e₁ c1 id x := by
    have ha := localJacobian_comp c1 e₁ e₂ continuousAt_id x1 hx₁ d1 hdiff
    have hb := localJacobian_comp c1 e₂ c2 hf x1 hx₂ dm (t2.1.differentiableWithinAt (by simp))
    simp only [Function.id_comp, Function.comp_id, id_eq] at ha hb; rw [hb, ha, ← Matrix.mul_assoc,
      (localJacobian e₂ c2 id (f x)).nonsing_inv_mul (isUnit_iff_ne_zero.mpr t2.2.ne'),
      Matrix.one_mul, Matrix.mul_assoc, j1, Matrix.mul_one]
  rw [gM.metric_compat e₁ he₁ c1 h1 x ⟨hx₁, x1⟩, gN.metric_compat e₂ he₂ c2 h2 (f x) ⟨hx₂, x2⟩, hJ,
    distToCO_chart_invariant t1.2 t2.2]

end
private lemma chartRep_apply_of_mem {d : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
   (e₁ : OpenPartialHomeomorph M (HalfSpace d)) (e₂ : OpenPartialHomeomorph N (HalfSpace d))
   (f : M → N) {u : Fin d → ℝ} (hu : u ∈ HalfSpace d) :
   chartRep e₁ e₂ f u = (e₂ (f (e₁.symm ⟨u, hu⟩))).1 := dif_pos hu
private lemma chartRep_apply_chart {d : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
   (e₁ : OpenPartialHomeomorph M (HalfSpace d)) (e₂ : OpenPartialHomeomorph N (HalfSpace d))
   (f : M → N) {x : M} (hx : x ∈ e₁.source) : chartRep e₁ e₂ f (e₁ x).1 = (e₂ (f x)).1 := by
 rw [chartRep_apply_of_mem _ _ _ (e₁ x).2, Subtype.coe_eta, e₁.left_inv hx]
private lemma halfSpace_mem_nhds {d : ℕ} {u : Fin d → ℝ} (hu : ∀ i : Fin d, i.1 = 0 → 0 < u i) :
   HalfSpace d ∈ nhds u := by
 by_cases hd : d = 0
 · subst hd; exact Filter.univ_mem' fun _ i => Fin.elim0 i
 · let i0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
   exact Filter.mem_of_superset ((isOpen_lt continuous_const (continuous_apply i0)).mem_nhds
     (hu i0 rfl)) fun u (h : 0 < u i0) i hi => by rw [show i = i0 from Fin.ext hi]; exact h.le
private lemma localJacobian_id_self {d : ℕ} {M : Type} [TopologicalSpace M]
   (e : OpenPartialHomeomorph M (HalfSpace d)) {x : M} (hx : x ∈ e.source) :
   localJacobian e e id x = 1 := by
 let U : Set (Fin d → ℝ) := Subtype.val '' e.target
 have hev : Set.EqOn (chartRep e e id) id (U ∩ HalfSpace d) := fun u ⟨⟨v, hv, hvu⟩, hh⟩ =>
   (chartRep_apply_of_mem e e id hh).trans (by
     rw [show (⟨u, hh⟩ : HalfSpace d) = v from Subtype.ext hvu.symm]
     exact (congrArg Subtype.val (e.right_inv hv)).trans hvu)
 obtain ⟨V, hVo, hVe⟩ := isOpen_induced_iff.mp e.open_target
 have hm : U ∈ nhdsWithin (e x).1 (HalfSpace d) := Filter.mem_of_superset (Filter.inter_mem
   (nhdsWithin_le_nhds (hVo.mem_nhds (show e x ∈ Subtype.val ⁻¹' V from hVe ▸ e.map_source hx)))
   self_mem_nhdsWithin) fun u ⟨huV, huh⟩ => ⟨⟨u, huh⟩, hVe ▸ huV, rfl⟩
 unfold localJacobian
 rw [((hasFDerivWithinAt_id (e x).1 (HalfSpace d)).congr_of_eventuallyEq
     (Filter.eventually_of_mem (Filter.inter_mem hm self_mem_nhdsWithin) hev)
     (chartRep_apply_chart e e id hx)).fderivWithin
     (uniqueDiffOn_halfSpace d _ (e x).2), ContinuousLinearMap.coe_id, LinearMap.toMatrix'_id]
private lemma orthogonal_det_eq_one_or_neg_one {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
   (hQ : Q.transpose * Q = 1) : Q.det = 1 ∨ Q.det = -1 := s1_p hQ
private lemma eigenvectorUnitary_mul_transpose {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
   (hS : S.IsHermitian) : (hS.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
     (hS.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ).transpose = 1 := (s1_h hS).1
private lemma eigenvectorUnitary_transpose_mul {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
   (hS : S.IsHermitian) : (hS.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ).transpose *
     (hS.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) = 1 := (s1_h hS).2
private lemma frobSq_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
   0 ≤ ∑ i : Fin d, ∑ j : Fin d, M i j ^ 2 := s1_k M
private lemma distToCO_nonneg' {d : ℕ} (hd : 1 ≤ d) {G H : Matrix (Fin d) (Fin d) ℝ}
   (hG : G.PosDef) (hH : H.PosDef) (A : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ distToCO G H A :=
 (distToCO_basic_properties hd hG hH A 0).1
private lemma distToCO_smul' {d : ℕ} (hd : 1 ≤ d) {G H : Matrix (Fin d) (Fin d) ℝ}
   (hG : G.PosDef) (hH : H.PosDef) {c : ℝ} (hc : 0 < c) (A : Matrix (Fin d) (Fin d) ℝ) :
   distToCO G H (c • A) = c * distToCO G H A :=
 (distToCO_basic_properties hd hG hH A 0).2.2.2.1 c hc
private lemma distToCO_zero_iff' {d : ℕ} (hd : 1 ≤ d) {G H : Matrix (Fin d) (Fin d) ℝ}
   (hG : G.PosDef) (hH : H.PosDef) (A : Matrix (Fin d) (Fin d) ℝ) :
   distToCO G H A = 0 ↔ A = 0 ∨ A ∈ ConformalMatrices G H :=
 (distToCO_basic_properties hd hG hH A 0).2.2.2.2.2
private lemma distToCO_mscale' {d : ℕ} (hd : 1 ≤ d) {G H : Matrix (Fin d) (Fin d) ℝ}
   (hG : G.PosDef) (hH : H.PosDef) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
   (A : Matrix (Fin d) (Fin d) ℝ) :
   distToCO ((a ^ 2) • G) ((b ^ 2) • H) A = b / a * distToCO G H A := by
 have hd1 : ∀ c : ℝ, 0 < c → 0 < (c • (1 : Matrix (Fin d) (Fin d) ℝ)).det := fun c hc => by
   rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]; exact pow_pos hc d
 have h := distToCO_chart_invariant (G := G) (H := H) (hd1 a ha) (hd1 b hb) (a⁻¹ • A)
 have hbi : (b • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = b⁻¹ • 1 := Matrix.inv_eq_left_inv
   (by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
     inv_mul_cancel₀ hb.ne', one_smul])
 simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
   Matrix.one_mul, Matrix.mul_one, smul_smul, ← sq, hbi] at h
 rw [show a * (a⁻¹ * b⁻¹) = b⁻¹ by rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul],
   distToCO_smul' hd hG hH (inv_pos.mpr ha),
   distToCO_smul' hd (hG.smul (pow_pos ha 2)) (hH.smul (pow_pos hb 2)) (inv_pos.mpr hb)] at h
 have hm := congrArg (b * ·) h
 rw [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul] at hm
 exact hm.trans (by ring)
private lemma frobSq_eq_trace {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
   (∑ i : Fin d, ∑ j : Fin d, M i j ^ 2) = Matrix.trace (M.transpose * M) := s1_m M
private lemma distToCO_bddBelow {d : ℕ} (G H A : Matrix (Fin d) (Fin d) ℝ) :
   BddBelow (homDist G H A '' ConformalMatrices G H) :=
 ⟨0, by rintro _ ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _⟩

/-- Directional partial derivative `∂_m φ(u)` along the `m`-th standard basis vector of `ℝ^d`. -/
noncomputable def coordDeriv {d : ℕ} (m : Fin d) (φ : (Fin d → ℝ) → ℝ) (u : Fin d → ℝ) : ℝ :=
  fderiv ℝ φ u (Pi.single m 1)

/-- Christoffel symbol of the first kind `Γ_{p, ab}(g) = (∂_a g_{bp} + ∂_b g_{ap} - ∂_p g_{ab})/2`
of a local metric tensor `g : ℝ^d → M_d(ℝ)`. -/
noncomputable def christoffelFirst {d : ℕ} (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → ℝ) (p a b : Fin d) : ℝ :=
  (coordDeriv a (fun w => g w b p) u + coordDeriv b (fun w => g w a p) u -
    coordDeriv p (fun w => g w a b) u) / 2

/-- Christoffel symbol of the second kind `Γ^m_{ab}(g) = ∑_p g^{mp} Γ_{p, ab}(g)`. -/
noncomputable def christoffelSecond {d : ℕ} (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → ℝ) (m a b : Fin d) : ℝ :=
  ∑ p : Fin d, (g u)⁻¹ m p * christoffelFirst g u p a b

/-- Covariant `(0, 4)` Riemann curvature tensor `R_{ijkl}(g)` in local coordinates on `ℝ^d`. -/
noncomputable def riemannCovariant {d : ℕ} (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → ℝ) (i j k l : Fin d) : ℝ :=
  (coordDeriv j (coordDeriv k (fun w => g w i l)) u +
    coordDeriv i (coordDeriv l (fun w => g w j k)) u -
    coordDeriv i (coordDeriv k (fun w => g w j l)) u -
    coordDeriv j (coordDeriv l (fun w => g w i k)) u) / 2 +
  ∑ p : Fin d, ∑ q : Fin d, (g u)⁻¹ p q *
    (christoffelFirst g u p j k * christoffelFirst g u q i l -
      christoffelFirst g u p i k * christoffelFirst g u q j l)

/-- Ricci curvature tensor `Ric_{ik}(g) = ∑_{j, l} g^{jl} R_{ijkl}(g)`. -/
noncomputable def ricciTensor {d : ℕ} (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → ℝ) (i k : Fin d) : ℝ :=
  ∑ j : Fin d, ∑ l : Fin d, (g u)⁻¹ j l * riemannCovariant g u i j k l

/-- Scalar curvature `Scal(g) = ∑_{i, k} g^{ik} Ric_{ik}(g)`. -/
noncomputable def scalarCurvature {d : ℕ} (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ k : Fin d, (g u)⁻¹ i k * ricciTensor g u i k

/-- Schouten tensor `P_{ik}(g) = (Ric_{ik}(g) - Scal(g)/(2(d-1)) g_{ik}) / (d - 2)`. -/
noncomputable def schoutenTensor {d : ℕ} (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → ℝ) (i k : Fin d) : ℝ :=
  (ricciTensor g u i k - scalarCurvature g u / (2 * ((d : ℝ) - 1)) * g u i k) / ((d : ℝ) - 2)

/-- Covariant `(0, 4)` Weyl conformal curvature tensor `W_{ijkl}(g) = R_{ijkl}(g) - (P ⊙ g)_{ijkl}`
obtained by subtracting the Kulkarni-Nomizu product of `schoutenTensor g` and `g`. -/
noncomputable def weylTensor {d : ℕ} (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → ℝ) (i j k l : Fin d) : ℝ :=
  riemannCovariant g u i j k l -
    (schoutenTensor g u i k * g u j l + schoutenTensor g u j l * g u i k -
      schoutenTensor g u i l * g u j k - schoutenTensor g u j k * g u i l)

/-- Covariant `(0, 3)` Cotton conformal tensor `C_{ijk}(g) = ∇_k P_{ij}(g) - ∇_j P_{ik}(g)`. -/
noncomputable def cottonTensor {d : ℕ} (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → ℝ) (i j k : Fin d) : ℝ :=
  (coordDeriv k (fun w => schoutenTensor g w i j) u -
    ∑ m : Fin d, (christoffelSecond g u m k i * schoutenTensor g u m j +
      christoffelSecond g u m k j * schoutenTensor g u i m)) -
  (coordDeriv j (fun w => schoutenTensor g w i k) u -
    ∑ m : Fin d, (christoffelSecond g u m j i * schoutenTensor g u m k +
      christoffelSecond g u m j k * schoutenTensor g u i m))

/-- Smooth compactly supported radial cutoff equal to `1` on `s ≤ 1/4` and `0` on `s ≥ 3/4`. -/
noncomputable def radialCutoff (s : ℝ) : ℝ :=
  Real.smoothTransition (2 * (3 / 4 - s))

/-- Explicit smooth positive-definite metric on `ℝ^d` (`d ≥ 4`) equal to `I_d` outside the unit
ball, equal to `diag(1 + u_2^2/2, 1, …, 1)` on `{‖u‖ ≤ 1/2}`, and carrying `W_{0202}(0) ≠ 0`. -/
noncomputable def weylObstructionMetric (d : ℕ) (u : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i =>
    1 + (@ite ℝ (i.1 = 0) (Classical.propDecidable _)
      ((1 / 2 : ℝ) * radialCutoff (∑ k : Fin d, u k ^ 2) *
        (∑ k : Fin d, @ite ℝ (k.1 = 2) (Classical.propDecidable _) (u k) 0) ^ 2) 0)

/-- Explicit smooth positive-definite metric on `ℝ^3` equal to `I_3` outside the unit ball, equal
to `diag(1 + u_1 u_2^2/6, 1, 1)` on `{‖u‖ ≤ 1/2}`, and carrying `C_{001}(0) = -1/12 ≠ 0`. -/
noncomputable def cottonObstructionMetric (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun i =>
    1 + (@ite ℝ (i = 0) (Classical.propDecidable _)
      ((1 / 6 : ℝ) * radialCutoff (∑ k : Fin 3, u k ^ 2) * u 1 * u 2 ^ 2) 0)
private lemma radialCutoff_contDiff : ContDiff ℝ (⊤ : ℕ∞) radialCutoff :=
 Real.smoothTransition.contDiff.comp
   (contDiff_const.mul (contDiff_const.sub contDiff_id))
private lemma radialCutoff_eq_one {s : ℝ} (hs : s ≤ 1 / 4) : radialCutoff s = 1 :=
 Real.smoothTransition.one_of_one_le (by linarith)
private lemma radialCutoff_eq_zero {s : ℝ} (hs : 3 / 4 ≤ s) : radialCutoff s = 0 :=
 Real.smoothTransition.zero_of_nonpos (by linarith)
private lemma radialCutoff_nonneg (s : ℝ) : 0 ≤ radialCutoff s :=
 Real.smoothTransition.nonneg _
private lemma radialCutoff_le_one (s : ℝ) : radialCutoff s ≤ 1 :=
 Real.smoothTransition.le_one _
section

open Finset Matrix ContinuousLinearMap
private noncomputable def s2_pb {d : ℕ} (Φ : (Fin d → ℝ) → (Fin d → ℝ)) (w : Fin d → ℝ) :
   Matrix (Fin d) (Fin d) ℝ := (LinearMap.toMatrix' (fderiv ℝ Φ w).toLinearMap).transpose *
   LinearMap.toMatrix' (fderiv ℝ Φ w).toLinearMap
private noncomputable def s2_f (w : Fin 3 → ℝ) : ℝ := (1 / 6 : ℝ) * w 1 * w 2 ^ 2
private lemma s2_wp (d : ℕ) (u : Fin d → ℝ) : (weylObstructionMetric d u).PosDef :=
 .diagonal fun i => by
   by_cases hi : i.1 = 0
   · simp only [hi, ↓reduceIte]; have := radialCutoff_nonneg (∑ k, u k ^ 2); positivity
   · simp [hi]
private lemma s2_cp (u : Fin 3 → ℝ) : (cottonObstructionMetric u).PosDef := .diagonal fun i => by
   by_cases hi : i = 0
   · subst hi; simp only [↓reduceIte]; set s := ∑ k : Fin 3, u k ^ 2
     by_cases hs : 3 / 4 ≤ s; · rw [radialCutoff_eq_zero hs]; norm_num
     · have : s = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by simp [s, Fin.sum_univ_three]
       have : -1 ≤ u 1 ∧ u 1 ≤ 1 := abs_le.mp (by
         rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (u 0), sq_nonneg (u 2)])
       have : -1 ≤ radialCutoff s * u 1 := by
         nlinarith [radialCutoff_nonneg s, radialCutoff_le_one s]
       have : u 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
       nlinarith [sq_nonneg (u 2), radialCutoff_nonneg s, radialCutoff_le_one s]
   · simp [hi]
private lemma s2_w1 {d : ℕ} {u : Fin d → ℝ} (hu : 3 / 4 ≤ ∑ k, u k ^ 2) :
   weylObstructionMetric d u = 1 := by
 unfold weylObstructionMetric; rw [radialCutoff_eq_zero hu]; ext i j
 by_cases h : i = j; · subst h; simp
 · simp [h]
private lemma s2_c1 {u : Fin 3 → ℝ} (hu : 3 / 4 ≤ ∑ k, u k ^ 2) :
   cottonObstructionMetric u = 1 := by
 unfold cottonObstructionMetric; rw [radialCutoff_eq_zero hu]; ext i j
 by_cases h : i = j; · subst h; by_cases hi : i = 0 <;> simp [hi]
 · simp [h]
private lemma s2_bl (d : ℕ) : ∀ᶠ u : Fin d → ℝ in nhds 0, ∑ k, u k ^ 2 < 1 / 4 :=
 (isOpen_lt (continuous_finsetSum _ fun k _ => (continuous_apply k).pow 2)
   continuous_const).mem_nhds (by simp)
private lemma s2_ct {d : ℕ} {φ : (Fin d → ℝ) → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) φ) (n : ℕ)
   {u : Fin d → ℝ} : ContDiffAt ℝ (n : WithTop ℕ∞) φ u :=
 h.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤))
private lemma s2_e2 {d : ℕ} {φ : (Fin d → ℝ) → ℝ} {u : Fin d → ℝ} (h : ContDiffAt ℝ 2 φ u) :
   ∀ᶠ w in nhds u, ContDiffAt ℝ 2 φ w := h.eventually (by simp)
private lemma s2_e3 {d : ℕ} {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
   {φ : (Fin d → ℝ) → α} {u : Fin d → ℝ} (h : ContDiffAt ℝ 3 φ u) :
   ∀ᶠ w in nhds u, ContDiffAt ℝ 3 φ w := h.eventually (by simp)
private lemma s2_cg {d : ℕ} (m : Fin d) {φ ψ : (Fin d → ℝ) → ℝ} {u : Fin d → ℝ}
   (h : φ =ᶠ[nhds u] ψ) : coordDeriv m φ u = coordDeriv m ψ u := by simp [coordDeriv, h.fderiv_eq]
private lemma s2_cg2 {d : ℕ} (m n : Fin d) {φ ψ : (Fin d → ℝ) → ℝ} {u : Fin d → ℝ}
   (h : φ =ᶠ[nhds u] ψ) : coordDeriv m (coordDeriv n φ) u = coordDeriv m (coordDeriv n ψ) u :=
 s2_cg m (h.eventually_nhds.mono fun _ => s2_cg n)
private lemma s2_cg3 {d : ℕ} (m p q : Fin d) {φ ψ : (Fin d → ℝ) → ℝ} {u : Fin d → ℝ}
   (h : φ =ᶠ[nhds u] ψ) : coordDeriv m (coordDeriv p (coordDeriv q φ)) u =
     coordDeriv m (coordDeriv p (coordDeriv q ψ)) u :=
 s2_cg m (h.eventually_nhds.mono fun _ => s2_cg2 p q)
private lemma s2_c0 {d : ℕ} (m : Fin d) (c : ℝ) (u : Fin d → ℝ) : coordDeriv m (fun _ => c) u = 0 :=
 by simp [coordDeriv]
private lemma s2_ap {d : ℕ} (m k : Fin d) (u : Fin d → ℝ) :
   coordDeriv m (fun w : Fin d → ℝ => w k) u = if m = k then 1 else 0 := by
 have hf : HasFDerivAt (fun w : Fin d → ℝ => w k) (proj k) u :=
   (proj (R := ℝ) (φ := fun _ : Fin d => ℝ) k).hasFDerivAt
 simp only [coordDeriv, hf.fderiv, proj_apply]
 by_cases h : m = k; · subst h; simp
 · rw [Pi.single_eq_of_ne' h, if_neg h]
private lemma s2_ad {d : ℕ} (m : Fin d) {φ ψ : (Fin d → ℝ) → ℝ} {u : Fin d → ℝ}
   (hφ : DifferentiableAt ℝ φ u) (hψ : DifferentiableAt ℝ ψ u) :
   coordDeriv m (fun w => φ w + ψ w) u = coordDeriv m φ u + coordDeriv m ψ u := by
 change fderiv ℝ (φ + ψ) u (Pi.single m 1) = _; rw [fderiv_add hφ hψ]; rfl
private lemma s2_sb {d : ℕ} (m : Fin d) {φ ψ : (Fin d → ℝ) → ℝ} {u : Fin d → ℝ}
   (hφ : DifferentiableAt ℝ φ u) (hψ : DifferentiableAt ℝ ψ u) :
   coordDeriv m (fun w => φ w - ψ w) u = coordDeriv m φ u - coordDeriv m ψ u := by
 change fderiv ℝ (φ - ψ) u (Pi.single m 1) = _; rw [fderiv_sub hφ hψ]; rfl
private lemma s2_ml {d : ℕ} (m : Fin d) {φ ψ : (Fin d → ℝ) → ℝ} {u : Fin d → ℝ}
   (hφ : DifferentiableAt ℝ φ u) (hψ : DifferentiableAt ℝ ψ u) :
   coordDeriv m (fun w => φ w * ψ w) u = coordDeriv m φ u * ψ u + φ u * coordDeriv m ψ u := by
 change fderiv ℝ (φ * ψ) u (Pi.single m 1) = _; rw [fderiv_mul hφ hψ]
 change (φ u • fderiv ℝ ψ u + ψ u • fderiv ℝ φ u) (Pi.single m 1) = _; simp [coordDeriv]; ring
private lemma s2_cm {d : ℕ} (m : Fin d) (c : ℝ) {φ : (Fin d → ℝ) → ℝ} {u : Fin d → ℝ}
   (hφ : DifferentiableAt ℝ φ u) : coordDeriv m (fun w => c * φ w) u = c * coordDeriv m φ u := by
 rw [s2_ml m (differentiableAt_const c) hφ, s2_c0, zero_mul, zero_add]
private lemma s2_dd {d : ℕ} {φ : (Fin d → ℝ) → ℝ} {u : Fin d → ℝ} (h : DifferentiableAt ℝ φ u)
   (c : ℝ) : DifferentiableAt ℝ (fun w => φ w / c) u := by
 simpa only [div_eq_inv_mul] using h.const_mul c⁻¹
private lemma s2_dv {d : ℕ} (m : Fin d) (c : ℝ) {φ : (Fin d → ℝ) → ℝ} {u : Fin d → ℝ}
   (hφ : DifferentiableAt ℝ φ u) : coordDeriv m (fun w => φ w / c) u = coordDeriv m φ u / c := by
 simp only [div_eq_inv_mul, s2_cm m c⁻¹ hφ]
private lemma s2_ds {d n : ℕ} {φ : Fin n → (Fin d → ℝ) → ℝ} {u : Fin d → ℝ}
   (h : ∀ i, DifferentiableAt ℝ (φ i) u) : DifferentiableAt ℝ (fun w => ∑ i, φ i w) u :=
 .fun_sum fun i _ => h i
private lemma s2_sm {d n : ℕ} (m : Fin d) {φ : Fin n → (Fin d → ℝ) → ℝ} {u : Fin d → ℝ}
   (hφ : ∀ i, DifferentiableAt ℝ (φ i) u) :
   coordDeriv m (fun w => ∑ i, φ i w) u = ∑ i, coordDeriv m (φ i) u := by
 simp only [coordDeriv, fderiv_fun_sum fun i _ => hφ i, _root_.sum_apply]
private lemma s2_ex {d : ℕ} (m : Fin d) {ψ : (Fin d → ℝ) → ℝ} {u : Fin d → ℝ}
   (hψ : DifferentiableAt ℝ ψ u) :
   coordDeriv m (fun w => Real.exp (2 * ψ w)) u = 2 * Real.exp (2 * ψ u) * coordDeriv m ψ u := by
 have h := (hψ.hasFDerivAt.const_mul (2 : ℝ)).exp
 simp only [coordDeriv, h.fderiv, _root_.smul_apply, smul_eq_mul]; ring
private lemma s2_dc {d : ℕ} (m : Fin d) {n : ℕ} {φ : (Fin d → ℝ) → ℝ} {u : Fin d → ℝ}
   (hφ : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) φ u) :
   ContDiffAt ℝ (n : WithTop ℕ∞) (coordDeriv m φ) u :=
 (ContinuousLinearMap.apply ℝ ℝ (Pi.single m (1 : ℝ))).contDiff.contDiffAt.comp u
   (hφ.fderiv_right (by norm_cast))
private lemma s2_d0 {d : ℕ} {φ : (Fin d → ℝ) → ℝ} {u : Fin d → ℝ}
   (h : ContDiffAt ℝ 3 φ u) : DifferentiableAt ℝ φ u := h.differentiableAt (by norm_num)
private lemma s2_d1 {d : ℕ} (m : Fin d) {φ : (Fin d → ℝ) → ℝ} {u : Fin d → ℝ}
   (h : ContDiffAt ℝ 3 φ u) : DifferentiableAt ℝ (coordDeriv m φ) u :=
 (s2_dc m (n := 2) h).differentiableAt (by norm_num)
private lemma s2_d2 {d : ℕ} (p q : Fin d) {φ : (Fin d → ℝ) → ℝ} {u : Fin d → ℝ}
   (h : ContDiffAt ℝ 3 φ u) :
   DifferentiableAt ℝ (coordDeriv p (coordDeriv q φ)) u :=
 (s2_dc p (n := 1) (s2_dc q (n := 2) h)).differentiableAt one_ne_zero
private lemma s2_sy {d : ℕ} (m n : Fin d) {φ : (Fin d → ℝ) → ℝ} {u : Fin d → ℝ}
   (hφ : ContDiffAt ℝ 2 φ u) :
   coordDeriv m (coordDeriv n φ) u = coordDeriv n (coordDeriv m φ) u := by
 have hdd := (hφ.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiableAt
   one_ne_zero
 have ha : ∀ k l : Fin d,
     coordDeriv k (coordDeriv l φ) u = fderiv ℝ (fderiv ℝ φ) u (Pi.single k 1) (Pi.single l 1) :=
   fun k l => by
     let ev : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single l 1)
     have hc : HasFDerivAt (coordDeriv l φ) (ev.comp (fderiv ℝ (fderiv ℝ φ) u)) u :=
       ev.hasFDerivAt.comp u hdd.hasFDerivAt
     simp [coordDeriv, hc.fderiv, ev]
 rw [ha m n, ha n m]; exact second_derivative_symmetric_of_eventually
   ((s2_e2 hφ).mono fun _ hw => (hw.differentiableAt (by norm_num)).hasFDerivAt)
   hdd.hasFDerivAt _ _
private lemma s2_rg {d : ℕ} {g₁ g₂ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {u : Fin d → ℝ}
   (h : g₁ =ᶠ[nhds u] g₂) (i j k l : Fin d) :
   riemannCovariant g₁ u i j k l = riemannCovariant g₂ u i j k l := by
 have e : ∀ a b, (fun w => g₁ w a b) =ᶠ[nhds u] fun w => g₂ w a b := fun a b =>
   h.mono fun _ hw => congrFun (congrFun hw a) b
 simp [riemannCovariant, christoffelFirst, show g₁ u = g₂ u from h.self_of_nhds,
   fun m a b => s2_cg m (e a b), fun m n a b => s2_cg2 m n (e a b)]
private lemma s2_si {d : ℕ} {E : ℝ} (hE : E ≠ 0) {M : Matrix (Fin d) (Fin d) ℝ}
   (hM : IsUnit M.det) : (E • M)⁻¹ = E⁻¹ • M⁻¹ := inv_eq_left_inv (by
   rw [smul_mul_smul_comm, inv_mul_cancel₀ hE, one_smul, M.nonsing_inv_mul hM])
private lemma s2_pf {d : ℕ} {Φ : (Fin d → ℝ) → (Fin d → ℝ)} {u : Fin d → ℝ}
   (hΦ : ContDiffAt ℝ 3 Φ u) (hinj : Function.Injective (fderiv ℝ Φ u))
   (i j k l : Fin d) : riemannCovariant (s2_pb Φ) u i j k l = 0 := by
 let g := s2_pb Φ; let pr := fun r : Fin d => proj (R := ℝ) (φ := fun _ : Fin d => ℝ) r
 have hc3 : ∀ r, ContDiffAt ℝ 3 (fun w => Φ w r) u := fun r => (pr r).contDiff.contDiffAt.comp u hΦ
 have hev := s2_e3 hΦ; let p1 := fun r a => coordDeriv a (fun z => Φ z r)
 let p2 := fun r a b => coordDeriv a (p1 r b) u
 let p3 := fun r m n a => coordDeriv m (coordDeriv n (p1 r a)) u
 have hJ : ∀ {w}, ContDiffAt ℝ 3 Φ w → ∀ r a,
     LinearMap.toMatrix' (fderiv ℝ Φ w).toLinearMap r a = p1 r a w := fun {w} hw r a => by
   have hr : HasFDerivAt (fun z => Φ z r) ((pr r).comp (fderiv ℝ Φ w)) w :=
     (pr r).hasFDerivAt.comp w (hw.differentiableAt (by norm_num)).hasFDerivAt
   simp [p1, pr, coordDeriv, hr.fderiv, LinearMap.toMatrix'_apply]
 have hge : ∀ a b, (fun w => g w a b) =ᶠ[nhds u] fun w => ∑ r, p1 r a w * p1 r b w :=
   fun a b => hev.mono fun _ hw => by
     simp only [g, s2_pb, mul_apply, transpose_apply, hJ hw]
 have d1 : ∀ r a, DifferentiableAt ℝ (p1 r a) u := fun r a => s2_d1 a (hc3 r)
 have hs2 : ∀ r a b, p2 r a b = p2 r b a := fun r a b => s2_sy a b ((hc3 r).of_le (by norm_num))
 have hs12 : ∀ r m n a, p3 r m n a = p3 r n m a := fun r m n a =>
   s2_sy m n (s2_dc a (n := 2) (hc3 r))
 have hs23 : ∀ r m n a, p3 r m n a = p3 r m a n := fun r m n a => s2_cg m (hev.mono fun w hw =>
   s2_sy n a (((pr r).contDiff.contDiffAt.comp w hw).of_le (by norm_num)))
 have hdg : ∀ m a b, coordDeriv m (fun w => g w a b) u =
     ∑ r, (p2 r m a * p1 r b u + p1 r a u * p2 r m b) := fun m a b => by
   rw [s2_cg m (hge a b), s2_sm m fun r => (d1 r a).fun_mul (d1 r b)]
   exact sum_congr rfl fun r _ => s2_ml m (d1 r a) (d1 r b)
 have hG : ∀ p a b, christoffelFirst g u p a b = ∑ r, p2 r a b * p1 r p u := fun p a b => by
   unfold christoffelFirst; rw [hdg, hdg, hdg, ← sum_add_distrib, ← sum_sub_distrib, sum_div]
   exact sum_congr rfl fun r _ => by rw [hs2 r b a, hs2 r p a, hs2 r p b]; ring
 have hddg : ∀ m n a b, coordDeriv m (coordDeriv n (fun w => g w a b)) u =
     ∑ r, (p3 r m n a * p1 r b u + p2 r n a * p2 r m b + p2 r m a * p2 r n b +
       p1 r a u * p3 r m n b) := fun m n a b => by
   have hne : coordDeriv n (fun w => g w a b) =ᶠ[nhds u] fun w =>
       ∑ r, (coordDeriv n (p1 r a) w * p1 r b w + p1 r a w * coordDeriv n (p1 r b) w) :=
     (hev.and (hge a b).eventually_nhds).mono fun w ⟨hw, hgw⟩ => by
       have d : ∀ r c, DifferentiableAt ℝ (p1 r c) w := fun r c =>
         s2_d1 c ((pr r).contDiff.contDiffAt.comp w hw)
       rw [s2_cg n hgw, s2_sm n fun r => (d r a).fun_mul (d r b)]
       exact sum_congr rfl fun r _ => s2_ml n (d r a) (d r b)
   have d2 : ∀ r c, DifferentiableAt ℝ (coordDeriv n (p1 r c)) u := fun r c => s2_d2 n c (hc3 r)
   rw [s2_cg m hne, s2_sm m fun r => ((d2 r a).fun_mul (d1 r b)).fun_add
     ((d1 r a).fun_mul (d2 r b))]
   refine sum_congr rfl fun r _ => ?_
   rw [s2_ad m ((d2 r a).fun_mul (d1 r b)) ((d1 r a).fun_mul (d2 r b)),
     s2_ml m (d2 r a) (d1 r b), s2_ml m (d1 r a) (d2 r b)]; dsimp only [p2, p3]; ring
 have hlin : (coordDeriv j (coordDeriv k (fun w => g w i l)) u +
     coordDeriv i (coordDeriv l (fun w => g w j k)) u -
     coordDeriv i (coordDeriv k (fun w => g w j l)) u -
     coordDeriv j (coordDeriv l (fun w => g w i k)) u) / 2 =
     ∑ r, (p2 r i k * p2 r j l - p2 r j k * p2 r i l) := by
   rw [hddg, hddg, hddg, hddg, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib, sum_div]
   exact sum_congr rfl fun r _ => by
     simp only [(hs23 r j k i).trans (hs12 r j i k), (hs23 r j l i).trans (hs12 r j i l),
       hs23 r i l j, hs23 r i k j, hs23 r i l k, hs23 r j l k, hs2 r k i, hs2 r l j, hs2 r k j,
       hs2 r l i, hs2 r j i, hs2 r l k]; ring
 set J := LinearMap.toMatrix' (fderiv ℝ Φ u).toLinearMap
 have hJu : IsUnit J.det := isUnit_iff_ne_zero.mpr fun h0 => by
   obtain ⟨v, hvn, hv0⟩ := exists_mulVec_eq_zero_iff.mpr h0
   exact hvn (hinj (by simpa [J, LinearMap.toMatrix'_mulVec] using hv0))
 have hpr : J * (g u)⁻¹ * J.transpose = 1 := by
   change J * (J.transpose * J)⁻¹ * J.transpose = 1
   rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc, J.mul_nonsing_inv hJu, Matrix.one_mul,
     J.transpose.nonsing_inv_mul (by rwa [det_transpose])]
 have hqp : ∀ a b c e, (∑ p, ∑ q, (g u)⁻¹ p q *
     (christoffelFirst g u p a b * christoffelFirst g u q c e)) =
     ∑ r, p2 r a b * p2 r c e := fun a b c e => by
   let F := fun p q r s => p2 r a b * p2 s c e * (J r p * (g u)⁻¹ p q * J s q)
   simp_rw [hG, ← hJ hΦ]
   have hl : (∑ p, ∑ q, (g u)⁻¹ p q * ((∑ r, p2 r a b * J r p) * (∑ s, p2 s c e * J s q))) =
       ∑ p, ∑ q, ∑ r, ∑ s, F p q r s := sum_congr rfl fun p _ => sum_congr rfl fun q _ => by
       rw [sum_mul, mul_sum]; refine sum_congr rfl fun r _ => ?_
       rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ => by dsimp [F]; ring
   have hr : ∑ r, p2 r a b * p2 r c e = ∑ r, ∑ s, ∑ p, ∑ q, F p q r s := by
     rw [show ∑ r, p2 r a b * p2 r c e =
       ∑ r, ∑ s, p2 r a b * p2 s c e * (J * (g u)⁻¹ * J.transpose) r s by
         rw [hpr]; simp [one_apply]]
     exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by
       simp only [F, mul_apply, transpose_apply, sum_mul, mul_sum]; exact sum_comm
   rw [hl, hr]; trans ∑ p, ∑ r, ∑ s, ∑ q, F p q r s
   · refine sum_congr rfl fun _ _ => ?_
     rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
   · rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
 unfold riemannCovariant; simp_rw [mul_sub, sum_sub_distrib]; change _ / 2 + (_ - _) = 0
 rw [hlin, hqp j k i l, hqp i k j l, ← sum_sub_distrib, ← sum_add_distrib]
 exact sum_eq_zero fun _ _ => by ring
private lemma s2_ij {d : ℕ} {Φ : (Fin d → ℝ) → (Fin d → ℝ)} {u : Fin d → ℝ}
   {M : Matrix (Fin d) (Fin d) ℝ} {s : ℝ} (hs : 0 < s) (hM : M.PosDef) (heq : s2_pb Φ u = s • M) :
   Function.Injective (fderiv ℝ Φ u) := by
 set J := LinearMap.toMatrix' (fderiv ℝ Φ u).toLinearMap
 have hJd : IsUnit J.det := isUnit_iff_ne_zero.mpr fun h0 => by
   have hd := congrArg Matrix.det heq
   rw [s2_pb, det_mul, det_transpose, h0, zero_mul, det_smul, Fintype.card_fin] at hd
   exact (mul_pos (pow_pos hs d) hM.det_pos).ne hd
 intro v₁ v₂ hv
 have hd0 : fderiv ℝ Φ u (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
 have := congrArg J⁻¹.mulVec (show J.mulVec (v₁ - v₂) = 0 by
   simpa [J, LinearMap.toMatrix'_mulVec] using hd0)
 rw [mulVec_mulVec, J.nonsing_inv_mul hJd, one_mulVec, mulVec_zero] at this
 exact sub_eq_zero.mp this
private lemma s2_lg {d : ℕ} (hd : 1 ≤ d) {k : ℕ} {Φ : (Fin d → ℝ) → (Fin d → ℝ)}
   {h : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
   (hΦ : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) Φ 0)
   (hh : ∀ a b, ContDiffAt ℝ (k : WithTop ℕ∞) (fun w => h w a b) 0) (hh₀ : h 0 = 1)
   (hconf : ∀ᶠ w in nhds 0, ∃ c : ℝ, 0 < c ∧ s2_pb Φ w = (c ^ 2) • h w) :
   ∃ ψ : (Fin d → ℝ) → ℝ, ContDiffAt ℝ (k : WithTop ℕ∞) ψ 0 ∧
     s2_pb Φ =ᶠ[nhds 0] fun w => Real.exp (2 * ψ w) • h w := by
 let i0 : Fin d := ⟨0, hd⟩; let s := fun w => s2_pb Φ w i0 i0 / h w i0 i0
 have hh00 : h 0 i0 i0 = 1 := by rw [hh₀]; simp
 have hgk : ContDiffAt ℝ (k : WithTop ℕ∞) (fun w => s2_pb Φ w i0 i0) 0 := by
   rw [show (fun w => s2_pb Φ w i0 i0) = fun w => ∑ r, fderiv ℝ Φ w (Pi.single i0 1) r ^ 2 from
     funext fun _ => by simp [s2_pb, mul_apply, LinearMap.toMatrix'_apply, sq]]
   exact ContDiffAt.sum fun r _ => ((proj (R := ℝ)
     (φ := fun _ : Fin d => ℝ) r).contDiff.contDiffAt.comp 0
     ((ContinuousLinearMap.apply ℝ (Fin d → ℝ) (Pi.single i0 1)).contDiff.contDiffAt.comp 0
       (hΦ.fderiv_right (by norm_cast)))).pow 2
 obtain ⟨c₀, hc₀, heq₀⟩ := hconf.self_of_nhds
 have hs0 : s 0 ≠ 0 := by
   have : s 0 = c₀ ^ 2 := by have := congrFun (congrFun heq₀ i0) i0; simp [s, this, hh00]
   rw [this]; positivity
 have hhp : ∀ᶠ w in nhds 0, 0 < h w i0 i0 :=
   (hh i0 i0).continuousAt.tendsto (by rw [hh00]; exact Ioi_mem_nhds zero_lt_one)
 refine ⟨fun w => Real.log (s w) / 2, ((hgk.div (hh i0 i0) (by linarith)).log hs0).div_const 2,
   (hconf.and hhp).mono fun w ⟨⟨c, hc, hcw⟩, hhw⟩ => ?_⟩
 have hsw : s w = c ^ 2 := (div_eq_iff hhw.ne').mpr (congrFun (congrFun hcw i0) i0)
 dsimp only; rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), hsw, Real.exp_log (sq_pos_of_pos hc), hcw]
private lemma s2_co {d : ℕ} (hd : 3 ≤ d) {h : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
   {ψ : (Fin d → ℝ) → ℝ} {u : Fin d → ℝ}
   (hh : ∀ a b, ContDiffAt ℝ 2 (fun w => h w a b) u)
   (hψ : ContDiffAt ℝ 2 ψ u) (hh₀ : h u = 1)
   (hdh₀ : ∀ m a b, coordDeriv m (fun w => h w a b) u = 0) :
   let B : Fin d → Fin d → ℝ := fun a c => coordDeriv a ψ u * coordDeriv c ψ u -
     coordDeriv a (coordDeriv c ψ) u - (∑ p, coordDeriv p ψ u ^ 2) / 2 * if a = c then 1 else 0
   let δ : Fin d → Fin d → ℝ := fun a c => if a = c then 1 else 0
   (∀ i j k l, riemannCovariant (fun w => Real.exp (2 * ψ w) • h w) u i j k l =
     Real.exp (2 * ψ u) * (riemannCovariant h u i j k l +
       (B i k * δ j l + B j l * δ i k - B i l * δ j k - B j k * δ i l))) ∧
   ∀ a c, schoutenTensor (fun w => Real.exp (2 * ψ w) • h w) u a c =
     schoutenTensor h u a c + B a c := by
 let g := fun w => Real.exp (2 * ψ w) • h w; set E := Real.exp (2 * ψ u)
 have hE : E ≠ 0 := (Real.exp_pos _).ne'; have hd3 : (3 : ℝ) ≤ d := Nat.cast_le.mpr hd
 have dψ := hψ.differentiableAt (by norm_num)
 have dE : DifferentiableAt ℝ (fun w => Real.exp (2 * ψ w)) u := (dψ.const_mul 2).exp
 have dh : ∀ x y, DifferentiableAt ℝ (fun w => h w x y) u := fun x y =>
   (hh x y).differentiableAt (by norm_num)
 let δ : Fin d → Fin d → ℝ := fun x y => if x = y then 1 else 0
 let A := fun m => coordDeriv m ψ u; let S := fun m n => coordDeriv m (coordDeriv n ψ) u
 have hhu : ∀ x y, h u x y = δ x y := fun x y => by rw [hh₀]; simp [δ, one_apply]
 have hgi : (g u)⁻¹ = E⁻¹ • 1 := by
   simpa [g, hh₀, E] using s2_si hE (by simp : IsUnit (1 : Matrix (Fin d) (Fin d) ℝ).det)
 have hdg : ∀ m x y, coordDeriv m (fun w => g w x y) u = 2 * E * A m * δ x y := fun m x y => by
   change coordDeriv m (fun w => Real.exp (2 * ψ w) * h w x y) u = _
   rw [s2_ml m dE (dh x y), s2_ex m dψ, hdh₀, hhu]; dsimp [E, A]; ring
 have hGh : ∀ p x y, christoffelFirst h u p x y = 0 := fun _ _ _ => by
   simp [christoffelFirst, hdh₀]
 have hGg : ∀ p x y, christoffelFirst g u p x y = E * (A x * δ y p + A y * δ x p - A p * δ x y) :=
   fun p x y => by unfold christoffelFirst; rw [hdg, hdg, hdg]; ring
 have hddg : ∀ m n x y, coordDeriv m (coordDeriv n (fun w => g w x y)) u = E *
     (coordDeriv m (coordDeriv n (fun w => h w x y)) u + (2 * S m n + 4 * A m * A n) * δ x y) :=
   fun m n x y => by
     have hev : coordDeriv n (fun w => g w x y) =ᶠ[nhds u] fun w =>
         2 * Real.exp (2 * ψ w) * coordDeriv n ψ w * h w x y +
           Real.exp (2 * ψ w) * coordDeriv n (fun z => h z x y) w :=
       ((s2_e2 hψ).and (s2_e2 (hh x y))).mono fun w ⟨h1, h2⟩ => by
         have d1 := h1.differentiableAt (by norm_num); have d2 := h2.differentiableAt (by norm_num)
         change coordDeriv n (fun z => Real.exp (2 * ψ z) * h z x y) w = _
         rw [s2_ml n (d1.const_mul 2).exp d2, s2_ex n d1]
     have dnψ := (s2_dc n (n := 1) hψ).differentiableAt one_ne_zero
     have dnh := (s2_dc n (n := 1) (hh x y)).differentiableAt one_ne_zero
     have d2E := dE.const_mul (2 : ℝ)
     rw [s2_cg m hev, s2_ad m ((d2E.fun_mul dnψ).fun_mul (dh x y)) (dE.fun_mul dnh),
       s2_ml m (d2E.fun_mul dnψ) (dh x y), s2_ml m d2E dnψ, s2_cm m 2 dE, s2_ml m dE dnh,
       s2_ex m dψ, hdh₀, hdh₀, hhu]; dsimp [E, A, S]; ring
 set G2 := ∑ p, A p ^ 2; let B : Fin d → Fin d → ℝ := fun x y => A x * A y - S x y - G2 / 2 * δ x y
 have hR : ∀ a b c e, riemannCovariant g u a b c e = E * (riemannCovariant h u a b c e +
     (B a c * δ b e + B b e * δ a c - B a e * δ b c - B b c * δ a e)) := fun a b c e => by
   have hq : ∀ r s t v, (∑ p, ∑ q, (g u)⁻¹ p q *
       (christoffelFirst g u p r s * christoffelFirst g u q t v)) =
       E * ((A r * δ s v + A s * δ r v) * A t + (A r * δ s t + A s * δ r t) * A v -
         2 * A r * A s * δ t v - 2 * A t * A v * δ r s + G2 * δ r s * δ t v) := fun r s t v => by
     have h1 : (∑ p, ∑ q, (g u)⁻¹ p q *
         (christoffelFirst g u p r s * christoffelFirst g u q t v)) =
         E * ∑ p, (A r * δ s p + A s * δ r p - A p * δ r s) *
           (A t * δ v p + A v * δ t p - A p * δ t v) := by
       simp only [hgi, Matrix.smul_apply, one_apply, smul_eq_mul, hGg, mul_sum]
       refine sum_congr rfl fun p _ => ?_
       rw [sum_eq_single p]; · simp; field_simp
       · intro q _ hq; simp [Ne.symm hq]
       · intro hp; exact (hp (mem_univ p)).elim
     have hδ1 : ∀ x y, ∑ p, δ x p * δ y p = δ x y := fun _ _ => by simp [δ]
     have hδ2 : ∀ x, ∑ p, δ x p * A p = A x := fun _ => by simp [δ]
     rw [h1]; congr 1
     rw [show (∑ p, (A r * δ s p + A s * δ r p - A p * δ r s) *
         (A t * δ v p + A v * δ t p - A p * δ t v)) =
         A r * A t * (∑ p, δ s p * δ v p) + A r * A v * (∑ p, δ s p * δ t p) -
         A r * δ t v * (∑ p, δ s p * A p) + A s * A t * (∑ p, δ r p * δ v p) +
         A s * A v * (∑ p, δ r p * δ t p) - A s * δ t v * (∑ p, δ r p * A p) -
         A t * δ r s * (∑ p, δ v p * A p) - A v * δ r s * (∑ p, δ t p * A p) + δ r s * δ t v * G2
       by simp only [G2, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
          exact sum_congr rfl fun _ _ => by ring, hδ1, hδ1, hδ1, hδ1, hδ2, hδ2, hδ2, hδ2]; ring
   have hδs : ∀ x y, δ x y = δ y x := fun _ _ => by simp [δ, eq_comm]
   unfold riemannCovariant; simp_rw [mul_sub, sum_sub_distrib]
   rw [hddg b c a e, hddg a e b c, hddg a c b e, hddg b e a c, hq b c a e, hq a c b e]
   simp only [hGh, mul_zero, sum_const_zero, add_zero, sub_zero, B, S,
     s2_sy b c hψ, s2_sy b e hψ, s2_sy a c hψ, s2_sy a e hψ, hδs b a, hδs c a, hδs c b]; ring
 set trB := ∑ m, B m m
 have hRic : ∀ x z, ricciTensor g u x z =
     ricciTensor h u x z + (((d : ℝ) - 2) * B x z + trB * δ x z) := fun x z => by
   simp_rw [show ricciTensor g u x z = E⁻¹ * ∑ y, riemannCovariant g u x y z y by
       simp [ricciTensor, hgi, one_apply, mul_sum],
     show ricciTensor h u x z = ∑ y, riemannCovariant h u x y z y by
       simp [ricciTensor, hh₀, one_apply],
     hR x _ z _, ← mul_sum, inv_mul_cancel_left₀ hE, sum_add_distrib]
   congr 1; simp only [sum_sub_distrib, sum_add_distrib]
   rw [show ∑ y, B x z * δ y y = d * B x z by simp [δ],
     show ∑ y, B y y * δ x z = trB * δ x z from (sum_mul ..).symm,
     show ∑ y, B x y * δ y z = B x z by simp [δ],
     show ∑ y, B y z * δ x y = B x z by simp [δ]]; ring
 have hSc : scalarCurvature g u = E⁻¹ * (scalarCurvature h u + 2 * ((d : ℝ) - 1) * trB) := by
   rw [show scalarCurvature g u = E⁻¹ * ∑ x, ricciTensor g u x x by
       simp [scalarCurvature, hgi, one_apply, mul_sum],
     show scalarCurvature h u = ∑ x, ricciTensor h u x x by
       simp [scalarCurvature, hh₀, one_apply]]
   congr 1; simp_rw [hRic, sum_add_distrib]; congr 1
   rw [← mul_sum, show ∑ x, trB * δ x x = d * trB by simp [δ, mul_comm]]; dsimp [trB]; ring
 refine ⟨hR, fun a c => ?_⟩
 change schoutenTensor g u a c = schoutenTensor h u a c + B a c; unfold schoutenTensor
 rw [hRic a c, hSc, show g u a c = E * δ a c by simp [g, E, hhu], hhu a c]
 have : (d : ℝ) - 1 ≠ 0 := by linarith
 have : (d : ℝ) - 2 ≠ 0 := by linarith
 field_simp; ring
private lemma s2_wj {d : ℕ} (hd : 4 ≤ d) :
   let h := weylObstructionMetric d
   h 0 = 1 ∧ (∀ a b, ContDiff ℝ (⊤ : ℕ∞) (fun u => h u a b)) ∧
     (∀ m a b, coordDeriv m (fun u => h u a b) 0 = 0) ∧
     ∀ m n a b, coordDeriv m (coordDeriv n (fun u => h u a b)) 0 =
       if m.1 = 2 ∧ n.1 = 2 ∧ a.1 = 0 ∧ b.1 = 0 then 1 else 0 := by
 let i2 : Fin d := ⟨2, by omega⟩; set h := weylObstructionMetric d
 have hsm : ∀ a b, ContDiff ℝ (⊤ : ℕ∞) (fun u => h u a b) := fun a b => by
   by_cases hab : a = b
   · subst hab; by_cases ha : a.1 = 0
     · rw [show (fun u => h u a a) = fun u => 1 + (1 / 2 : ℝ) * radialCutoff (∑ k, u k ^ 2) *
           (∑ k, @ite ℝ (k.1 = 2) (Classical.propDecidable _) (u k) 0) ^ 2 from
         funext fun u => by simp [h, weylObstructionMetric, ha]]
       refine contDiff_const.add ((contDiff_const.mul (radialCutoff_contDiff.comp
         (.sum fun k _ => (contDiff_apply ℝ ℝ k).pow 2))).mul ((ContDiff.sum fun k _ => ?_).pow 2))
       by_cases hk : k.1 = 2 <;> simp only [hk, ↓reduceIte]
       · exact contDiff_apply ℝ ℝ k
       · exact contDiff_const
     · rw [show (fun u => h u a a) = fun _ => 1 from funext fun u => by
         simp [h, weylObstructionMetric, ha]]; exact contDiff_const
   · rw [show (fun u => h u a b) = fun _ => 0 from funext fun u => by
       simp [h, weylObstructionMetric, hab]]; exact contDiff_const
 have hev : ∀ a b, (fun u => h u a b) =ᶠ[nhds 0] fun u =>
     if a.1 = 0 ∧ b.1 = 0 then 1 + (1 / 2 : ℝ) * u i2 ^ 2 else if a = b then 1 else 0 :=
   fun a b => (s2_bl d).mono fun u hu => by
     have hs2 : (∑ k, @ite ℝ (k.1 = 2) (Classical.propDecidable _) (u k) 0) = u i2 := by
       rw [sum_eq_single i2]; · simp [i2]
       · intro k _ hk; simp [show k.1 ≠ 2 from fun hc => hk (Fin.ext hc)]
       · intro hi; exact (hi (mem_univ i2)).elim
     have hrc := radialCutoff_eq_one (le_of_lt hu)
     by_cases hab : a = b
     · subst hab; by_cases ha : a.1 = 0 <;> simp [h, weylObstructionMetric, hrc, hs2, ha]
     · simp [h, weylObstructionMetric, hab,
         show ¬(a.1 = 0 ∧ b.1 = 0) from fun hc => hab (Fin.ext (hc.1.trans hc.2.symm))]
 have hdu : ∀ m u, coordDeriv m (fun w : Fin d → ℝ => 1 + (1 / 2 : ℝ) * w i2 ^ 2) u =
     if m = i2 then u i2 else 0 := fun m u => by
   have d2 : DifferentiableAt ℝ (fun w : Fin d → ℝ => w i2) u := differentiableAt_apply i2 u
   rw [show (fun w : Fin d → ℝ => 1 + (1 / 2 : ℝ) * w i2 ^ 2) =
       fun w => 1 + (1 / 2 : ℝ) * (w i2 * w i2) from funext fun _ => by ring,
     s2_ad m (differentiableAt_const 1) ((d2.fun_mul d2).const_mul _), s2_c0, zero_add,
     s2_cm m _ (d2.fun_mul d2), s2_ml m d2 d2, s2_ap]
   by_cases hm : m = i2 <;> simp [hm]; ring
 refine ⟨by
     ext a b; have hb : h 0 a b = _ := (hev a b).self_of_nhds
     rw [hb]; by_cases hab : a = b
     · subst hab; by_cases ha : a.1 = 0 <;> simp [ha]
     · simp [hab, show ¬(a.1 = 0 ∧ b.1 = 0) from fun hc => hab (Fin.ext (hc.1.trans hc.2.symm))],
   hsm, fun m a b => ?_, fun m n a b => ?_⟩
 · rw [s2_cg m (hev a b)]; split_ifs
   · rw [hdu]; simp
   · exact s2_c0 m 1 0
   · exact s2_c0 m 0 0
 · rw [s2_cg2 m n (hev a b)]; by_cases h00 : a.1 = 0 ∧ b.1 = 0
   · simp only [h00, and_self, and_true, ↓reduceIte]; rw [funext (hdu n)]
     by_cases hn : n = i2; · subst hn; simp [s2_ap, Fin.ext_iff, i2]
     · simp [hn, show n.1 ≠ 2 from fun hc => hn (Fin.ext hc), s2_c0]
   · simp only [h00, and_false, ↓reduceIte]; rw [funext (s2_c0 n _), s2_c0]
end

/-- Exact nonvanishing Weyl curvature `W_{0202}(0) = -(d - 3)/(2(d - 1)) ≠ 0` of
`weylObstructionMetric d` for every dimension `d ≥ 4`, together with global smoothness, positive
definiteness, and Euclidean flatness outside the unit ball. -/
theorem weylTensor_weylObstructionMetric_zero {d : ℕ} (hd : 4 ≤ d) :
    let i0 : Fin d := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) hd⟩
    let i2 : Fin d := ⟨2, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.succ_lt_succ
      (Nat.zero_lt_succ 1))) hd⟩
    weylTensor (weylObstructionMetric d) 0 i0 i2 i0 i2 =
        -((d : ℝ) - 3) / (2 * ((d : ℝ) - 1)) ∧
      weylTensor (weylObstructionMetric d) 0 i0 i2 i0 i2 ≠ 0 ∧
      (∀ u : Fin d → ℝ, (weylObstructionMetric d u).PosDef) ∧
      (∀ a b : Fin d, ContDiff ℝ (⊤ : ℕ∞) (fun u => weylObstructionMetric d u a b)) ∧
      (∀ u : Fin d → ℝ, 3 / 4 ≤ ∑ k : Fin d, u k ^ 2 → weylObstructionMetric d u = 1) := by
  let i0 : Fin d := ⟨0, by omega⟩; let i2 : Fin d := ⟨2, by omega⟩
  have hi02 : i0 ≠ i2 := fun hc => by cases congrArg Fin.val hc
  obtain ⟨h0, hsm, hdh0, hddh0⟩ := s2_wj hd; set h := weylObstructionMetric d
  have hR0 : ∀ a b c e, riemannCovariant h 0 a b c e =
      ((if b.1 = 2 ∧ c.1 = 2 ∧ a.1 = 0 ∧ e.1 = 0 then (1 : ℝ) else 0) +
        (if a.1 = 2 ∧ e.1 = 2 ∧ b.1 = 0 ∧ c.1 = 0 then 1 else 0) -
        (if a.1 = 2 ∧ c.1 = 2 ∧ b.1 = 0 ∧ e.1 = 0 then 1 else 0) -
        (if b.1 = 2 ∧ e.1 = 2 ∧ a.1 = 0 ∧ c.1 = 0 then 1 else 0)) / 2 := fun _ _ _ _ => by
    simp [riemannCovariant, christoffelFirst, hdh0, hddh0]
  have hRic : ∀ a c, ricciTensor h 0 a c =
      if (a = i0 ∧ c = i0) ∨ (a = i2 ∧ c = i2) then -(1 / 2) else 0 := fun a c => by
    rw [show ricciTensor h 0 a c = ∑ j, riemannCovariant h 0 a j c j by
      simp [ricciTensor, h0, Matrix.one_apply]]; simp_rw [hR0]
    by_cases h1 : a = i0 ∧ c = i0
    · rcases h1 with ⟨rfl, rfl⟩; rw [Finset.sum_eq_single i2]; · simp [i0, i2]; norm_num
      · intro j _ hj; simp [i0, show j.1 ≠ 2 from fun hc => hj (Fin.ext hc)]
      · intro hi; exact (hi (Finset.mem_univ i2)).elim
    · by_cases h2 : a = i2 ∧ c = i2
      · rcases h2 with ⟨rfl, rfl⟩; rw [Finset.sum_eq_single i0]; · simp [i0, i2]; norm_num
        · intro j _ hj; simp [i2, show j.1 ≠ 0 from fun hc => hj (Fin.ext hc)]
        · intro hi; exact (hi (Finset.mem_univ i0)).elim
      · simp only [h1, h2, or_self, ↓reduceIte]; refine Finset.sum_eq_zero fun j _ => ?_
        simp [show ¬(j.1 = 2 ∧ c.1 = 2 ∧ a.1 = 0 ∧ j.1 = 0) by omega,
          show ¬(a.1 = 2 ∧ j.1 = 2 ∧ j.1 = 0 ∧ c.1 = 0) by omega,
          show ¬(a.1 = 2 ∧ c.1 = 2 ∧ j.1 = 0) from fun hc => h2 ⟨Fin.ext hc.1, Fin.ext hc.2.1⟩,
          show ¬(j.1 = 2 ∧ a.1 = 0 ∧ c.1 = 0) from fun hc => h1 ⟨Fin.ext hc.2.1, Fin.ext hc.2.2⟩]
  have hSc : scalarCurvature h 0 = -1 := by
    rw [show scalarCurvature h 0 = ∑ a, ricciTensor h 0 a a by
        simp [scalarCurvature, h0, Matrix.one_apply],
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi02.symm, Finset.mem_univ i2⟩),
      Finset.sum_eq_zero fun x hx => by
        simp [hRic, (Finset.mem_erase.mp hx).1,
          (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1],
      hRic i0 i0, hRic i2 i2]; simp; norm_num
  have hd4 : (4 : ℝ) ≤ d := Nat.cast_le.mpr hd
  have hW : weylTensor h 0 i0 i2 i0 i2 = -((d : ℝ) - 3) / (2 * ((d : ℝ) - 1)) := by
    unfold weylTensor schoutenTensor; rw [hR0, hRic, hRic, hRic, hRic, hSc, h0]
    simp only [and_self, true_or, or_true, hi02, hi02.symm, false_and, and_false, or_self,
      ↓reduceIte, Matrix.one_apply_eq, Matrix.one_apply_ne hi02, Matrix.one_apply_ne hi02.symm]
    simp only [i0, i2, and_self, Nat.reduceEqDiff, false_and, and_false, ↓reduceIte]
    have : (d : ℝ) - 1 ≠ 0 := by linarith
    have : (d : ℝ) - 2 ≠ 0 := by linarith
    field_simp; ring
  exact ⟨hW, hW.symm ▸ div_ne_zero (by linarith) (by linarith), s2_wp d, hsm, fun _ => s2_w1⟩

/-- Local Weyl non-conformal-flatness (`d ≥ 4`): no `C^3` conformal immersion
(orientation-preserving
or orientation-reversing) exists from any neighborhood of `0 ∈ ℝ^d` equipped with
`weylObstructionMetric d` into flat Euclidean space `(ℝ^d, I_d)`. -/
theorem not_localConformalImmersion_weylObstruction {d : ℕ} (hd : 4 ≤ d)
    (Φ : (Fin d → ℝ) → (Fin d → ℝ))
    (hΦ : ContDiffAt ℝ (3 : WithTop ℕ∞) Φ 0)
    (hconf : ∀ᶠ u in nhds (0 : Fin d → ℝ), ∃ c : ℝ, 0 < c ∧
      (LinearMap.toMatrix' (fderiv ℝ Φ u).toLinearMap).transpose *
        LinearMap.toMatrix' (fderiv ℝ Φ u).toLinearMap =
        (c ^ 2) • weylObstructionMetric d u) : False := by
  obtain ⟨-, hWn, hpos, -, -⟩ := weylTensor_weylObstructionMetric_zero hd
  obtain ⟨h0, hsm, hdh0, -⟩ := s2_wj hd
  have hc2 := fun a b => s2_ct (hsm a b) 2 (u := 0)
  obtain ⟨ψ, hψ, hge⟩ := s2_lg (by omega) (k := 2) hΦ hc2 h0 hconf
  obtain ⟨c₀, hc₀, heq₀⟩ := hconf.self_of_nhds
  let g := fun w => Real.exp (2 * ψ w) • weylObstructionMetric d w
  have hRf : ∀ a b c e, riemannCovariant g 0 a b c e = 0 := fun a b c e =>
    (s2_rg hge.symm a b c e).trans (s2_pf hΦ (s2_ij (sq_pos_of_pos hc₀) (hpos 0) heq₀) a b c e)
  obtain ⟨hR, hP⟩ := s2_co (by omega) hc2 hψ h0 hdh0
  let i0 : Fin d := ⟨0, by omega⟩; let i2 : Fin d := ⟨2, by omega⟩
  have hhu : ∀ a c, weylObstructionMetric d 0 a c = if a = c then 1 else 0 := fun a c => by
    rw [h0]; simp [Matrix.one_apply]
  have hcov : weylTensor g 0 i0 i2 i0 i2 =
      Real.exp (2 * ψ 0) * weylTensor (weylObstructionMetric d) 0 i0 i2 i0 i2 := by
    unfold weylTensor; rw [hR i0 i2 i0 i2, hP i0 i0, hP i2 i2, hP i0 i2, hP i2 i0]
    simp only [g, Matrix.smul_apply, smul_eq_mul, hhu]; ring
  have hWg : weylTensor g 0 i0 i2 i0 i2 = 0 := by
    simp [weylTensor, schoutenTensor, scalarCurvature, ricciTensor, hRf]
  exact hWn ((mul_eq_zero.mp (hWg ▸ hcov).symm).resolve_left (Real.exp_pos _).ne')

section

open Finset Matrix ContinuousLinearMap
private lemma s2_f1 (m : Fin 3) (u : Fin 3 → ℝ) : coordDeriv m s2_f u =
   if m = 1 then (1 / 6 : ℝ) * u 2 ^ 2 else if m = 2 then (1 / 3 : ℝ) * u 1 * u 2 else 0 := by
 have d1 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => w 1) u := differentiableAt_apply 1 u
 have d2 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => w 2) u := differentiableAt_apply 2 u
 rw [show s2_f = fun w : Fin 3 → ℝ => (1 / 6 : ℝ) * (w 1 * (w 2 * w 2)) from
     funext fun _ => by simp [s2_f]; ring,
   s2_cm m _ (d1.fun_mul (d2.fun_mul d2)), s2_ml m d1 (d2.fun_mul d2), s2_ml m d2 d2, s2_ap, s2_ap]
 fin_cases m <;> simp <;> ring
private lemma s2_f2 (m n : Fin 3) (u : Fin 3 → ℝ) : coordDeriv m (coordDeriv n s2_f) u =
   if (m = 1 ∧ n = 2) ∨ (m = 2 ∧ n = 1) then (1 / 3 : ℝ) * u 2
   else if m = 2 ∧ n = 2 then (1 / 3 : ℝ) * u 1 else 0 := by
 have d1 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => w 1) u := differentiableAt_apply 1 u
 have d2 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => w 2) u := differentiableAt_apply 2 u
 rw [funext (s2_f1 n)]
 fin_cases n <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
   ↓reduceIte]
 · simp [s2_c0]
 · rw [show (fun x : Fin 3 → ℝ => (1 / 6 : ℝ) * x 2 ^ 2) =
       fun x => (1 / 6 : ℝ) * (x 2 * x 2) from funext fun _ => by ring,
     s2_cm m _ (d2.fun_mul d2), s2_ml m d2 d2, s2_ap]
   fin_cases m <;> simp; ring
 · rw [show (fun x : Fin 3 → ℝ => (1 / 3 : ℝ) * x 1 * x 2) =
       fun x => (1 / 3 : ℝ) * (x 1 * x 2) from funext fun _ => by ring,
     s2_cm m _ (d1.fun_mul d2), s2_ml m d1 d2, s2_ap, s2_ap]
   fin_cases m <;> simp
private lemma s2_f3 (m a b : Fin 3) : coordDeriv m (coordDeriv a (coordDeriv b s2_f)) 0 =
   if (m = 1 ∧ a = 2 ∧ b = 2) ∨ (m = 2 ∧ a = 1 ∧ b = 2) ∨ (m = 2 ∧ a = 2 ∧ b = 1)
   then (1 / 3 : ℝ) else 0 := by
 rw [funext (s2_f2 a b)]
 fin_cases m <;> fin_cases a <;> fin_cases b <;>
   simp [s2_c0, s2_cm, differentiableAt_apply, s2_ap]
private lemma s2_cj :
   let h := cottonObstructionMetric
   h 0 = 1 ∧ (∀ a b, ContDiff ℝ (⊤ : ℕ∞) (fun u => h u a b)) ∧
     (∀ r s, (fun w => h w r s) =ᶠ[nhds 0]
       fun w => (if r = s then 1 else 0) + if r = 0 ∧ s = 0 then s2_f w else 0) ∧
     (∀ m r s, coordDeriv m (fun w => h w r s) 0 = 0) ∧
     (∀ m n r s, coordDeriv m (coordDeriv n (fun w => h w r s)) 0 = 0) ∧
     ∀ p q, DifferentiableAt ℝ (fun w => (h w)⁻¹ p q) 0 ∧ (h 0)⁻¹ p q = (if p = q then 1 else 0) ∧
       ∀ m, coordDeriv m (fun w => (h w)⁻¹ p q) 0 = 0 := by
 set h := cottonObstructionMetric; have hfc : ContDiff ℝ (⊤ : ℕ∞) s2_f := by unfold s2_f; fun_prop
 have hfd : ∀ w, DifferentiableAt ℝ s2_f w := fun _ => (s2_ct hfc 3).differentiableAt (by norm_num)
 have hh0 : h 0 = 1 := by
   ext a b; by_cases hab : a = b; · subst hab; fin_cases a <;> simp [h, cottonObstructionMetric]
   · simp [h, cottonObstructionMetric, hab]
 have hsm : ∀ a b, ContDiff ℝ (⊤ : ℕ∞) (fun u => h u a b) := fun a b => by
   by_cases hab : a = b
   · subst hab; by_cases ha : a = 0
     · subst ha; rw [show (fun u => h u 0 0) = fun u =>
           1 + radialCutoff (∑ k, u k ^ 2) * s2_f u from funext fun u => by
         simp [h, s2_f, cottonObstructionMetric]; ring]
       exact contDiff_const.add ((radialCutoff_contDiff.comp
         (.sum fun k _ => (contDiff_apply ℝ ℝ k).pow 2)).mul hfc)
     · rw [show (fun u => h u a a) = fun _ => 1 from funext fun u => by
         simp [h, cottonObstructionMetric, ha]]; exact contDiff_const
   · rw [show (fun u => h u a b) = fun _ => 0 from funext fun u => by
       simp [h, cottonObstructionMetric, hab]]; exact contDiff_const
 have hev : ∀ r s, (fun w => h w r s) =ᶠ[nhds 0]
     fun w => (if r = s then 1 else 0) + if r = 0 ∧ s = 0 then s2_f w else 0 := fun r s =>
   (s2_bl 3).mono fun w hw => by
     fin_cases r <;> fin_cases s <;>
       simp [h, s2_f, cottonObstructionMetric, radialCutoff_eq_one (le_of_lt hw)]
 have h1f : ∀ q, coordDeriv q (fun w => (1 : ℝ) + s2_f w) = coordDeriv q s2_f := fun q =>
   funext fun w => by rw [s2_ad q (differentiableAt_const 1) (hfd w), s2_c0, zero_add]
 refine ⟨hh0, hsm, hev, fun m r s => ?_, fun m n r s => ?_, fun p q => ?_⟩
 · rw [s2_cg m (hev r s)]; by_cases hrs : r = 0 ∧ s = 0
   · rcases hrs with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]
     rw [congrFun (h1f m) 0, s2_f1]; fin_cases m <;> simp
   · simp only [hrs, ↓reduceIte, add_zero, s2_c0]
 · rw [s2_cg2 m n (hev r s)]; by_cases hrs : r = 0 ∧ s = 0
   · rcases hrs with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]; rw [h1f n, s2_f2]; simp
   · simp only [hrs, ↓reduceIte, add_zero]; rw [funext (s2_c0 n _), s2_c0]
 · have hpos : ∀ᶠ w in nhds 0, 0 < 1 + s2_f w := (continuous_const.add
     hfc.continuous).continuousAt.tendsto (Ioi_mem_nhds (by norm_num [s2_f]))
   have hiev : (fun w => (h w)⁻¹ p q) =ᶠ[nhds 0]
       fun w => if p = q then (if p = 0 then (1 + s2_f w)⁻¹ else 1) else 0 :=
     ((s2_bl 3).and hpos).mono fun w ⟨hw, hpf⟩ => by
       have hi : (h w)⁻¹ = diagonal fun i => if i = 0 then (1 + s2_f w)⁻¹ else 1 :=
         inv_eq_left_inv (by
           ext r s; by_cases hrs : r = s
           · subst hrs; have hne : (1 : ℝ) + 6⁻¹ * w 1 * w 2 ^ 2 ≠ 0 := by
               simpa [s2_f, one_div] using hpf.ne'
             fin_cases r <;> simp [h, s2_f, cottonObstructionMetric,
               radialCutoff_eq_one (le_of_lt hw), inv_mul_cancel₀ hne]
           · simp [h, cottonObstructionMetric, hrs])
       change (h w)⁻¹ p q = _; rw [hi]; by_cases hpq : p = q <;> simp [hpq]
   refine ⟨DifferentiableAt.congr_of_eventuallyEq (by
       split_ifs
       · exact ((differentiableAt_const 1).fun_add (hfd 0)).inv (by norm_num [s2_f])
       · exact differentiableAt_const 1
       · exact differentiableAt_const 0) hiev, by rw [hh0, inv_one]; simp [one_apply], fun m => ?_⟩
   rw [s2_cg m hiev]; split_ifs
   · have h2 : HasFDerivAt (fun w => ((1 : ℝ) + s2_f w)⁻¹) _ 0 :=
       (hasDerivAt_inv (by norm_num [s2_f] : (1 : ℝ) + s2_f 0 ≠ 0)).comp_hasFDerivAt 0
         ((hasFDerivAt_const (1 : ℝ) (0 : Fin 3 → ℝ)).add (hfd 0).hasFDerivAt)
     have hfm : fderiv ℝ s2_f 0 (Pi.single m 1) = 0 := by
       change coordDeriv m s2_f 0 = 0; rw [s2_f1]; fin_cases m <;> simp
     simp [coordDeriv, h2.fderiv, hfm]
   · exact s2_c0 m 1 0
   · exact s2_c0 m 0 0
private noncomputable def s2_pv (m a c : Fin 3) : ℝ :=
 let T := fun p q r s : Fin 3 =>
   if r = 0 ∧ s = 0 then coordDeriv m (coordDeriv p (coordDeriv q s2_f)) 0 else 0
 let dR := fun x y z t => (T y z x t + T x t y z - T x z y t - T y t x z) / 2
 (∑ j, dR a j c j) - (1 / 4 : ℝ) * (∑ p, ∑ j, dR p j p j) * if a = c then 1 else 0
private lemma s2_mq (m : Fin 3) {a b a' b' : (Fin 3 → ℝ) → ℝ}
   (da : DifferentiableAt ℝ a 0) (db : DifferentiableAt ℝ b 0)
   (da' : DifferentiableAt ℝ a' 0) (db' : DifferentiableAt ℝ b' 0)
   (ha : a 0 = a' 0 ∧ coordDeriv m a 0 = coordDeriv m a' 0)
   (hb : b 0 = b' 0 ∧ coordDeriv m b 0 = coordDeriv m b' 0) :
   a 0 * b 0 = a' 0 * b' 0 ∧
     coordDeriv m (fun w => a w * b w) 0 = coordDeriv m (fun w => a' w * b' w) 0 :=
 ⟨by rw [ha.1, hb.1], by rw [s2_ml m da db, s2_ml m da' db', ha.1, ha.2, hb.1, hb.2]⟩
private lemma s2_dp {E : (Fin 3 → ℝ) → ℝ} (hE : ContDiffAt ℝ 3 E 0)
   (hEnz : ∀ w, E w ≠ 0) (m a c : Fin 3) :
   coordDeriv m (fun w => schoutenTensor (fun z => E z • cottonObstructionMetric z) w a c) 0 -
     coordDeriv m (fun w => schoutenTensor (fun z => E z • 1) w a c) 0 = s2_pv m a c := by
 obtain ⟨hh0, hsm, hhe, -, -, hinv⟩ := s2_cj
 let g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun z => E z • cottonObstructionMetric z
 let e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun z => E z • 1
 have fc : ∀ w, ContDiffAt ℝ 3 s2_f w := fun _ => s2_ct (by unfold s2_f; fun_prop) 3
 have f0 : s2_f 0 = 0 := by simp [s2_f]
 have df : ∀ q, coordDeriv q s2_f 0 = 0 := fun q => by rw [s2_f1]; fin_cases q <;> simp
 have ddf : ∀ p q, coordDeriv p (coordDeriv q s2_f) 0 = 0 := fun p q => by rw [s2_f2]; simp
 have ef1 : ∀ q, coordDeriv q (fun w => E w * s2_f w) 0 = 0 := fun q => by
   rw [s2_ml q (s2_d0 hE) (s2_d0 (fc 0)), f0, df]; ring
 have ef2e : ∀ p q, coordDeriv p (coordDeriv q (fun w => E w * s2_f w)) =ᶠ[nhds 0]
     fun w => coordDeriv p (coordDeriv q E) w * s2_f w + coordDeriv q E w * coordDeriv p s2_f w +
       coordDeriv p E w * coordDeriv q s2_f w + E w * coordDeriv p (coordDeriv q s2_f) w :=
   fun p q => (s2_e3 hE).mono fun w hw => by
     have h1 : coordDeriv q (fun z => E z * s2_f z) =ᶠ[nhds w]
         fun z => coordDeriv q E z * s2_f z + E z * coordDeriv q s2_f z :=
       (s2_e3 hw).mono fun z hz => s2_ml q (s2_d0 hz) (s2_d0 (fc z))
     rw [s2_cg p h1, s2_ad p ((s2_d1 q hw).fun_mul (s2_d0 (fc w)))
         ((s2_d0 hw).fun_mul (s2_d1 q (fc w))), s2_ml p (s2_d1 q hw) (s2_d0 (fc w)),
       s2_ml p (s2_d0 hw) (s2_d1 q (fc w))]; ring
 have ef2 : ∀ p q, coordDeriv p (coordDeriv q (fun w => E w * s2_f w)) 0 = 0 := fun p q => by
   have h0 := (ef2e p q).self_of_nhds; dsimp only at h0; rw [h0, f0, df, df, ddf]; ring
 have ef3 : ∀ p q, coordDeriv m (coordDeriv p (coordDeriv q (fun w => E w * s2_f w))) 0 =
     E 0 * coordDeriv m (coordDeriv p (coordDeriv q s2_f)) 0 := fun p q => by
   have t1 := (s2_d2 p q hE).fun_mul (s2_d0 (fc 0))
   have t2 := (s2_d1 q hE).fun_mul (s2_d1 p (fc 0))
   have t3 := (s2_d1 p hE).fun_mul (s2_d1 q (fc 0))
   rw [s2_cg m (ef2e p q), s2_ad m ((t1.fun_add t2).fun_add t3)
       ((s2_d0 hE).fun_mul (s2_d2 p q (fc 0))), s2_ad m (t1.fun_add t2) t3, s2_ad m t1 t2,
     s2_ml m (s2_d2 p q hE) (s2_d0 (fc 0)), s2_ml m (s2_d1 q hE) (s2_d1 p (fc 0)),
     s2_ml m (s2_d1 p hE) (s2_d1 q (fc 0)), s2_ml m (s2_d0 hE) (s2_d2 p q (fc 0)),
     f0, df, df, df, ddf, ddf, ddf]; ring
 have c1 : ∀ r s, ContDiffAt ℝ 3 (fun w => g w r s) 0 := fun r s => hE.mul (s2_ct (hsm r s) 3)
 have c2 : ∀ r s, ContDiffAt ℝ 3 (fun w => e w r s) 0 := fun _ _ => hE.mul contDiffAt_const
 have hse : ∀ r s, (fun w => g w r s - e w r s) =ᶠ[nhds 0] fun w =>
     if r = 0 ∧ s = 0 then E w * s2_f w else 0 := fun r s => (hhe r s).mono fun w hw => by
   have hr : cottonObstructionMetric w r s = _ := hw
   change E w * cottonObstructionMetric w r s - E w * (1 : Matrix (Fin 3) (Fin 3) ℝ) r s = _
   rw [hr, one_apply]; split_ifs <;> ring
 have hs2 : ∀ p q r s, coordDeriv p (coordDeriv q (fun w => g w r s - e w r s)) =ᶠ[nhds 0]
     fun w => coordDeriv p (coordDeriv q (fun z => g z r s)) w -
       coordDeriv p (coordDeriv q (fun z => e z r s)) w := fun p q r s =>
   ((s2_e3 (c1 r s)).and (s2_e3 (c2 r s))).mono fun _ ⟨k1, k2⟩ => by
     rw [s2_cg p (((s2_e3 k1).and (s2_e3 k2)).mono fun _ ⟨j1, j2⟩ =>
       s2_sb q (s2_d0 j1) (s2_d0 j2)), s2_sb p (s2_d1 q k1) (s2_d1 q k2)]
 have d1e : ∀ q r s, coordDeriv q (fun w => g w r s) 0 = coordDeriv q (fun w => e w r s) 0 :=
   fun q r s => sub_eq_zero.mp (by
     rw [← s2_sb q (s2_d0 (c1 r s)) (s2_d0 (c2 r s)), s2_cg q (hse r s)]
     split_ifs; · exact ef1 q
     · exact s2_c0 q 0 0)
 have d2e : ∀ p q r s, coordDeriv p (coordDeriv q (fun w => g w r s)) 0 =
     coordDeriv p (coordDeriv q (fun w => e w r s)) 0 := fun p q r s => sub_eq_zero.mp (by
   have h0 := (hs2 p q r s).self_of_nhds; dsimp only at h0; rw [← h0, s2_cg2 p q (hse r s)]
   by_cases hrs : r = 0 ∧ s = 0; · simp only [hrs, and_self, ↓reduceIte, ef2]
   · simp only [hrs, ↓reduceIte]; rw [funext (s2_c0 q 0), s2_c0])
 let T := fun p q r s : Fin 3 =>
   if r = 0 ∧ s = 0 then coordDeriv m (coordDeriv p (coordDeriv q s2_f)) 0 else 0
 have d3e : ∀ p q r s, coordDeriv m (coordDeriv p (coordDeriv q (fun w => g w r s))) 0 -
     coordDeriv m (coordDeriv p (coordDeriv q (fun w => e w r s))) 0 = E 0 * T p q r s :=
   fun p q r s => by
     rw [← s2_sb m (s2_d2 p q (c1 r s)) (s2_d2 p q (c2 r s)), ← s2_cg m (hs2 p q r s),
       s2_cg3 m p q (hse r s)]
     by_cases hrs : r = 0 ∧ s = 0; · simp only [T, hrs, and_self, ↓reduceIte, ef3]
     · simp only [T, hrs, ↓reduceIte, mul_zero]; rw [funext (s2_c0 q 0), funext (s2_c0 p 0), s2_c0]
 have dEi : DifferentiableAt ℝ (fun w => (E w)⁻¹) 0 := s2_d0 (hE.inv (hEnz 0))
 have i1f : ∀ p q, (fun w => (g w)⁻¹ p q) =
     fun w => (E w)⁻¹ * (cottonObstructionMetric w)⁻¹ p q := fun _ _ => funext fun w => by
   rw [s2_si (hEnz w) (isUnit_iff_ne_zero.mpr (s2_cp w).det_pos.ne')]; rfl
 have i2f : ∀ p q, (fun w => (e w)⁻¹ p q) = fun w => (E w)⁻¹ * if p = q then 1 else 0 :=
   fun _ _ => funext fun w => by rw [s2_si (hEnz w) (by simp)]; simp [one_apply]
 have i1d : ∀ p q, DifferentiableAt ℝ (fun w => (g w)⁻¹ p q) 0 := fun p q => by
   rw [i1f]; exact dEi.fun_mul (hinv p q).1
 have i2d : ∀ p q, DifferentiableAt ℝ (fun w => (e w)⁻¹ p q) 0 := fun p q => by
   rw [i2f]; exact dEi.fun_mul (differentiableAt_const _)
 have ie : ∀ p q, (g 0)⁻¹ p q = (e 0)⁻¹ p q ∧
     coordDeriv m (fun w => (g w)⁻¹ p q) 0 = coordDeriv m (fun w => (e w)⁻¹ p q) 0 := fun p q =>
   ⟨by rw [congrFun (i1f p q) 0, congrFun (i2f p q) 0, (hinv p q).2.1], by
     rw [i1f, i2f, s2_ml m dEi (hinv p q).1, s2_ml m dEi (differentiableAt_const _),
       (hinv p q).2.1, (hinv p q).2.2 m, s2_c0]⟩
 have h4 : ∀ {f1 f2 f3 f4 : (Fin 3 → ℝ) → ℝ}, DifferentiableAt ℝ f1 0 → DifferentiableAt ℝ f2 0 →
     DifferentiableAt ℝ f3 0 → DifferentiableAt ℝ f4 0 →
     DifferentiableAt ℝ (fun w => (f1 w + f2 w - f3 w - f4 w) / 2) 0 ∧
       coordDeriv m (fun w => (f1 w + f2 w - f3 w - f4 w) / 2) 0 =
         (coordDeriv m f1 0 + coordDeriv m f2 0 - coordDeriv m f3 0 - coordDeriv m f4 0) / 2 :=
   fun d1 d2 d3 d4 => ⟨s2_dd (((d1.fun_add d2).fun_sub d3).fun_sub d4) 2, by
     rw [s2_dv m 2 (((d1.fun_add d2).fun_sub d3).fun_sub d4),
       s2_sb m ((d1.fun_add d2).fun_sub d3) d4, s2_sb m (d1.fun_add d2) d3, s2_ad m d1 d2]⟩
 let C3 := fun k : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ =>
   ∀ r s, ContDiffAt ℝ 3 (fun w => k w r s) 0
 have hG3 : ∀ {k}, C3 k → ∀ p x y, DifferentiableAt ℝ (fun w => christoffelFirst k w p x y) 0 ∧
     coordDeriv m (fun w => christoffelFirst k w p x y) 0 =
       (coordDeriv m (coordDeriv x (fun w => k w y p)) 0 +
         coordDeriv m (coordDeriv y (fun w => k w x p)) 0 -
         coordDeriv m (coordDeriv p (fun w => k w x y)) 0) / 2 := fun hk p x y => by
   simpa only [christoffelFirst, sub_zero, s2_c0] using
     h4 (s2_d1 x (hk y p)) (s2_d1 y (hk x p)) (s2_d1 p (hk x y)) (differentiableAt_const 0)
 have hGe : ∀ p x y, christoffelFirst g 0 p x y = christoffelFirst e 0 p x y ∧
     coordDeriv m (fun w => christoffelFirst g w p x y) 0 =
       coordDeriv m (fun w => christoffelFirst e w p x y) 0 := fun p x y =>
   ⟨by simp [christoffelFirst, d1e], by rw [(hG3 c1 p x y).2, (hG3 c2 p x y).2, d2e, d2e, d2e]⟩
 let dR := fun x y z t => (T y z x t + T x t y z - T x z y t - T y t x z) / 2
 have hRe : ∀ x y z t, riemannCovariant g 0 x y z t = riemannCovariant e 0 x y z t ∧
     DifferentiableAt ℝ (fun w => riemannCovariant g w x y z t) 0 ∧
     DifferentiableAt ℝ (fun w => riemannCovariant e w x y z t) 0 ∧
     coordDeriv m (fun w => riemannCovariant g w x y z t) 0 -
       coordDeriv m (fun w => riemannCovariant e w x y z t) 0 = E 0 * dR x y z t :=
   fun x y z t => by
     let Q := fun k p q w => christoffelFirst k w p y z * christoffelFirst k w q x t -
       christoffelFirst k w p x z * christoffelFirst k w q y t
     have dl := fun {k} (hk : C3 k) => h4 (s2_d2 y z (hk x t)) (s2_d2 x t (hk y z))
       (s2_d2 x z (hk y t)) (s2_d2 y t (hk x z))
     have ds := fun {k} (hk : C3 k) p q => ((hG3 hk p y z).1.fun_mul (hG3 hk q x t).1).fun_sub
       ((hG3 hk p x z).1.fun_mul (hG3 hk q y t).1)
     have dq1 := s2_ds fun p => s2_ds fun q => (i1d p q).fun_mul (ds c1 p q)
     have dq2 := s2_ds fun p => s2_ds fun q => (i2d p q).fun_mul (ds c2 p q)
     refine ⟨by simp [riemannCovariant, d2e, (ie _ _).1, (hGe _ _ _).1],
       (dl c1).1.fun_add dq1, (dl c2).1.fun_add dq2, ?_⟩
     have hqe : coordDeriv m (fun w => ∑ p, ∑ q, (g w)⁻¹ p q * Q g p q w) 0 =
         coordDeriv m (fun w => ∑ p, ∑ q, (e w)⁻¹ p q * Q e p q w) 0 := by
       rw [s2_sm m fun p => s2_ds fun q => (i1d p q).fun_mul (ds c1 p q),
         s2_sm m fun p => s2_ds fun q => (i2d p q).fun_mul (ds c2 p q)]
       refine sum_congr rfl fun p _ => ?_
       rw [s2_sm m fun q => (i1d p q).fun_mul (ds c1 p q),
         s2_sm m fun q => (i2d p q).fun_mul (ds c2 p q)]
       refine sum_congr rfl fun q _ => (s2_mq m (i1d p q) (ds c1 p q) (i2d p q) (ds c2 p q)
         (ie p q) ?_).2
       have m1 := s2_mq m (hG3 c1 p y z).1 (hG3 c1 q x t).1 (hG3 c2 p y z).1 (hG3 c2 q x t).1
         (hGe p y z) (hGe q x t)
       have m2 := s2_mq m (hG3 c1 p x z).1 (hG3 c1 q y t).1 (hG3 c2 p x z).1 (hG3 c2 q y t).1
         (hGe p x z) (hGe q y t)
       exact ⟨by rw [m1.1, m2.1], by
         rw [s2_sb m ((hG3 c1 p y z).1.fun_mul (hG3 c1 q x t).1)
             ((hG3 c1 p x z).1.fun_mul (hG3 c1 q y t).1),
           s2_sb m ((hG3 c2 p y z).1.fun_mul (hG3 c2 q x t).1)
             ((hG3 c2 p x z).1.fun_mul (hG3 c2 q y t).1), m1.2, m2.2]⟩
     unfold riemannCovariant
     rw [s2_ad m (dl c1).1 dq1, s2_ad m (dl c2).1 dq2, hqe, (dl c1).2, (dl c2).2]
     dsimp only [dR]; linarith [d3e y z x t, d3e x t y z, d3e x z y t, d3e y t x z]
 have hcs : ∀ (v v' : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ),
     (∀ j l, DifferentiableAt ℝ (v j l) 0 ∧ DifferentiableAt ℝ (v' j l) 0 ∧ v j l 0 = v' j l 0) →
     coordDeriv m (fun w => ∑ j, ∑ l, (g w)⁻¹ j l * v j l w) 0 -
       coordDeriv m (fun w => ∑ j, ∑ l, (e w)⁻¹ j l * v' j l w) 0 =
       (E 0)⁻¹ * ∑ j, (coordDeriv m (v j j) 0 - coordDeriv m (v' j j) 0) := fun v v' hv => by
   rw [s2_sm m fun j => s2_ds fun l => (i1d j l).fun_mul (hv j l).1,
     s2_sm m fun j => s2_ds fun l => (i2d j l).fun_mul (hv j l).2.1, ← sum_sub_distrib, mul_sum]
   refine sum_congr rfl fun j _ => ?_
   rw [s2_sm m fun l => (i1d j l).fun_mul (hv j l).1,
     s2_sm m fun l => (i2d j l).fun_mul (hv j l).2.1, ← sum_sub_distrib]
   have ht : ∀ l, coordDeriv m (fun w => (g w)⁻¹ j l * v j l w) 0 -
       coordDeriv m (fun w => (e w)⁻¹ j l * v' j l w) 0 =
       (E 0)⁻¹ * (if j = l then 1 else 0) * (coordDeriv m (v j l) 0 - coordDeriv m (v' j l) 0) :=
     fun l => by
       rw [s2_ml m (i1d j l) (hv j l).1, s2_ml m (i2d j l) (hv j l).2.1, (ie j l).1, (ie j l).2,
         (hv j l).2.2, congrFun (i2f j l) 0]; ring
   simp [ht]
 have hRc : ∀ r s, ricciTensor g 0 r s = ricciTensor e 0 r s ∧
     DifferentiableAt ℝ (fun w => ricciTensor g w r s) 0 ∧
     DifferentiableAt ℝ (fun w => ricciTensor e w r s) 0 ∧
     coordDeriv m (fun w => ricciTensor g w r s) 0 -
       coordDeriv m (fun w => ricciTensor e w r s) 0 = ∑ j, dR r j s j := fun r s =>
   ⟨by simp [ricciTensor, (ie _ _).1, (hRe _ _ _ _).1],
     s2_ds fun j => s2_ds fun l => (i1d j l).fun_mul (hRe r j s l).2.1,
     s2_ds fun j => s2_ds fun l => (i2d j l).fun_mul (hRe r j s l).2.2.1, by
     have h := hcs (fun j l w => riemannCovariant g w r j s l)
       (fun j l w => riemannCovariant e w r j s l)
       fun j l => ⟨(hRe r j s l).2.1, (hRe r j s l).2.2.1, (hRe r j s l).1⟩
     simp_rw [(hRe r _ s _).2.2.2, ← mul_sum, inv_mul_cancel_left₀ (hEnz 0)] at h; exact h⟩
 have hSc : coordDeriv m (fun w => scalarCurvature g w) 0 -
     coordDeriv m (fun w => scalarCurvature e w) 0 = (E 0)⁻¹ * ∑ p, ∑ j, dR p j p j := by
   have h := hcs (fun p q w => ricciTensor g w p q) (fun p q w => ricciTensor e w p q)
     fun p q => ⟨(hRc p q).2.1, (hRc p q).2.2.1, (hRc p q).1⟩
   simp_rw [(hRc _ _).2.2.2] at h; exact h
 have hPd : ∀ {k}, DifferentiableAt ℝ (fun w => ricciTensor k w a c) 0 →
     DifferentiableAt ℝ (fun w => scalarCurvature k w) 0 →
     DifferentiableAt ℝ (fun w => k w a c) 0 → coordDeriv m (fun w => schoutenTensor k w a c) 0 =
       coordDeriv m (fun w => ricciTensor k w a c) 0 -
         (1 / 4 : ℝ) * (coordDeriv m (fun w => scalarCurvature k w) 0 * k 0 a c +
           scalarCurvature k 0 * coordDeriv m (fun w => k w a c) 0) := fun {k} dRi dSc dk => by
   rw [show (fun w => schoutenTensor k w a c) =
       fun w => ricciTensor k w a c - (1 / 4 : ℝ) * (scalarCurvature k w * k w a c) from
     funext fun _ => by unfold schoutenTensor; norm_num; ring,
     s2_sb m dRi ((dSc.fun_mul dk).const_mul _), s2_cm m _ (dSc.fun_mul dk), s2_ml m dSc dk]
 rw [hPd (hRc a c).2.1 (s2_ds fun p => s2_ds fun q => (i1d p q).fun_mul (hRc p q).2.1)
     (s2_d0 (c1 a c)),
   hPd (hRc a c).2.2.1 (s2_ds fun p => s2_ds fun q => (i2d p q).fun_mul (hRc p q).2.2.1)
     (s2_d0 (c2 a c)), show scalarCurvature g 0 = scalarCurvature e 0 by
     simp [scalarCurvature, (ie _ _).1, (hRc _ _).1], d1e m a c,
   show g 0 a c = E 0 * if a = c then 1 else 0 by simp [g, hh0, one_apply],
   show e 0 a c = E 0 * if a = c then 1 else 0 by simp [e, one_apply]]
 have h2 : (coordDeriv m (fun w => scalarCurvature g w) 0 -
     coordDeriv m (fun w => scalarCurvature e w) 0) * (E 0 * if a = c then 1 else 0) =
     (∑ p, ∑ j, dR p j p j) * if a = c then 1 else 0 := by have := hEnz 0; rw [hSc]; field_simp
 unfold s2_pv; linarith [(hRc a c).2.2.2]
private lemma s2_P1 (w : Fin 3 → ℝ) (a c : Fin 3) :
   schoutenTensor (fun _ : Fin 3 → ℝ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) w a c = 0 := by
 have hc : ∀ m x y, coordDeriv m (fun _ : Fin 3 → ℝ => (1 : Matrix (Fin 3) (Fin 3) ℝ) x y) = 0 :=
   fun m _ _ => funext (s2_c0 m _)
 have hR : ∀ x y z t, riemannCovariant (fun _ : Fin 3 → ℝ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) w
     x y z t = 0 := fun _ _ _ _ => by simp [riemannCovariant, christoffelFirst, hc]
 simp [schoutenTensor, scalarCurvature, ricciTensor, hR]
private lemma s2_p0 (m a c : Fin 3) :
   coordDeriv m (fun w => schoutenTensor cottonObstructionMetric w a c) 0 = s2_pv m a c := by
 have h := s2_dp (E := fun _ => 1) contDiffAt_const (fun _ => one_ne_zero) m a c
 simpa only [one_smul, s2_P1, s2_c0, sub_zero] using h
end

/-- Exact nonvanishing Cotton tensor components `C_{001}(0) = -1/12`, `C_{010}(0) = 1/12`,
`C_{212}(0) = -1/12`, `C_{221}(0) = 1/12` of `cottonObstructionMetric` on `ℝ^3`, together with
global smoothness, positive definiteness, and Euclidean flatness outside the unit ball. -/
theorem cottonTensor_cottonObstructionMetric_zero :
    cottonTensor cottonObstructionMetric 0 0 0 1 = -(1 / 12) ∧
      cottonTensor cottonObstructionMetric 0 0 1 0 = 1 / 12 ∧
      cottonTensor cottonObstructionMetric 0 2 1 2 = -(1 / 12) ∧
      cottonTensor cottonObstructionMetric 0 2 2 1 = 1 / 12 ∧
      cottonTensor cottonObstructionMetric 0 0 0 1 ≠ 0 ∧
      (∀ u : Fin 3 → ℝ, (cottonObstructionMetric u).PosDef) ∧
      (∀ a b : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun u => cottonObstructionMetric u a b)) ∧
      (∀ u : Fin 3 → ℝ, 3 / 4 ≤ ∑ k : Fin 3, u k ^ 2 → cottonObstructionMetric u = 1) := by
  set h := cottonObstructionMetric; obtain ⟨-, hsm, -, d1, d2, -⟩ := s2_cj
  have hR : ∀ x y z t, riemannCovariant h 0 x y z t = 0 := fun _ _ _ _ => by
    simp [riemannCovariant, christoffelFirst, h, d1, d2]
  have hP : ∀ r s, schoutenTensor h 0 r s = 0 := fun _ _ => by
    simp [schoutenTensor, scalarCurvature, ricciTensor, hR]
  have ev : ∀ a b c, cottonTensor h 0 a b c = s2_pv c a b - s2_pv b a c := fun _ _ _ => by
    simp [cottonTensor, christoffelSecond, christoffelFirst, h, d1, hP, s2_p0]
  have c1 : cottonTensor h 0 0 0 1 = -(1 / 12) := by
    simp [ev, s2_pv, Fin.sum_univ_three, s2_f3]; norm_num
  refine ⟨c1, ?_, ?_, ?_, by rw [c1]; norm_num, s2_cp, hsm, fun _ => s2_c1⟩
  · simp [ev, s2_pv, Fin.sum_univ_three, s2_f3]; norm_num
  · simp [ev, s2_pv, Fin.sum_univ_three, s2_f3]; norm_num
  · simp [ev, s2_pv, Fin.sum_univ_three, s2_f3]; norm_num

/-- Local Cotton non-conformal-flatness (`d = 3`): no `C^4` conformal immersion
(orientation-preserving or orientation-reversing) exists from any neighborhood of `0 ∈ ℝ^3`
equipped with `cottonObstructionMetric` into flat Euclidean space `(ℝ^3, I_3)`. -/
theorem not_localConformalImmersion_cottonObstruction
    (Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hΦ : ContDiffAt ℝ (4 : WithTop ℕ∞) Φ 0)
    (hconf : ∀ᶠ u in nhds (0 : Fin 3 → ℝ), ∃ c : ℝ, 0 < c ∧
      (LinearMap.toMatrix' (fderiv ℝ Φ u).toLinearMap).transpose *
        LinearMap.toMatrix' (fderiv ℝ Φ u).toLinearMap =
        (c ^ 2) • cottonObstructionMetric u) : False := by
  have hC1 := cottonTensor_cottonObstructionMetric_zero.1
  let h := cottonObstructionMetric; obtain ⟨hh0, hsm, -, hd1, hd2, -⟩ := s2_cj
  obtain ⟨ψ, hψ, hge⟩ := s2_lg (by norm_num) (k := 3) hΦ (fun a b => s2_ct (hsm a b) 3) hh0 hconf
  let E : (Fin 3 → ℝ) → ℝ := fun w => Real.exp (2 * ψ w)
  have hPg : ∀ᶠ u in nhds 0, ∀ a c, schoutenTensor (fun z => E z • h z) u a c = 0 :=
    ((s2_e3 (hΦ.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4))).and hge.eventually_nhds).mono
      fun u ⟨hΦu, hgu⟩ a c => by
        have hRu : ∀ x y z t, riemannCovariant (fun z => E z • h z) u x y z t = 0 :=
          fun x y z t => (s2_rg (Filter.EventuallyEq.symm hgu) x y z t).trans
            (s2_pf hΦu (s2_ij (Real.exp_pos _) (s2_cp u) hgu.self_of_nhds) x y z t)
        simp [schoutenTensor, scalarCurvature, ricciTensor, hRu]
  let A := fun w a => coordDeriv a ψ w; let S := fun w a b => coordDeriv a (coordDeriv b ψ) w
  let B := fun w a c => A w a * A w c - S w a c - (∑ p, A w p ^ 2) / 2 * if a = c then 1 else 0
  have hψ2 : ContDiffAt ℝ 2 ψ 0 := hψ.of_le (by norm_num)
  have hR0 : ∀ x y z t, riemannCovariant h 0 x y z t = 0 := fun _ _ _ _ => by
    simp [riemannCovariant, christoffelFirst, h, hd1, hd2]
  have hPh0 : ∀ a c, schoutenTensor h 0 a c = 0 := fun _ _ => by
    simp [schoutenTensor, scalarCurvature, ricciTensor, hR0]
  have hB0 : ∀ a c, B 0 a c = 0 := fun a c => by
    have hr := (s2_co (by norm_num) (fun x y => s2_ct (hsm x y) 2) hψ2 hh0 hd1).2 a c
    change schoutenTensor (fun z => E z • h z) 0 a c = _ + B 0 a c at hr
    rw [hPg.self_of_nhds a c, hPh0 a c, zero_add] at hr; exact hr.symm
  have hPg0 : ∀ᶠ w in nhds 0, ∀ a c, schoutenTensor (fun z => E z • 1) w a c = B w a c :=
    (s2_e2 hψ2).mono fun w hψw a c => by
      have hr := (s2_co (by norm_num) (h := fun _ => 1) (fun _ _ => contDiffAt_const) hψw rfl
        (fun m _ _ => s2_c0 m _ w)).2 a c
      change schoutenTensor (fun z => E z • 1) w a c = _ + B w a c at hr
      rwa [s2_P1, zero_add] at hr
  have hdB : coordDeriv 1 (fun w => B w 0 0) 0 - coordDeriv 0 (fun w => B w 0 1) 0 = 0 := by
    have dA : ∀ a, DifferentiableAt ℝ (fun w => A w a) 0 := fun a => s2_d1 a hψ
    have dS : ∀ a b, DifferentiableAt ℝ (fun w => S w a b) 0 := fun a b => s2_d2 a b hψ
    have hSe : ∀ a b, S 0 a b = A 0 a * A 0 b - (∑ p, A 0 p ^ 2) / 2 * if a = b then 1 else 0 :=
      fun a b => by have := hB0 a b; dsimp only [B] at this; linarith
    have hTc : coordDeriv 1 (fun w => S w 0 0) 0 = coordDeriv 0 (fun w => S w 0 1) 0 :=
      (s2_sy 1 0 (s2_dc 0 (n := 2) hψ)).trans (s2_cg 0 ((s2_e3 hψ).mono fun _ hw =>
        s2_sy 1 0 (hw.of_le (by norm_num))))
    have hdA2 : ∀ p, coordDeriv 1 (fun w => A w p ^ 2) 0 = 2 * A 0 p * S 0 1 p := fun p => by
      simp_rw [sq]; rw [s2_ml 1 (dA p) (dA p)]; change S 0 1 p * A 0 p + A 0 p * S 0 1 p = _; ring
    have dA2 : ∀ p, DifferentiableAt ℝ (fun w => A w p ^ 2) 0 := fun p => (dA p).pow 2
    have h1 : coordDeriv 1 (fun w => B w 0 0) 0 =
        2 * A 0 0 * S 0 1 0 - coordDeriv 1 (fun w => S w 0 0) 0 - ∑ p, A 0 p * S 0 1 p := by
      simp only [B, ↓reduceIte, mul_one]
      rw [s2_sb 1 (((dA 0).fun_mul (dA 0)).fun_sub (dS 0 0)) (s2_dd (s2_ds dA2) 2),
        s2_sb 1 ((dA 0).fun_mul (dA 0)) (dS 0 0), s2_ml 1 (dA 0) (dA 0),
        s2_dv 1 2 (s2_ds dA2), s2_sm 1 dA2]
      simp_rw [hdA2]; change S 0 1 0 * A 0 0 + A 0 0 * S 0 1 0 - _ - _ = _
      simp [Fin.sum_univ_three]; ring
    have h0 : coordDeriv 0 (fun w => B w 0 1) 0 =
        S 0 0 0 * A 0 1 + A 0 0 * S 0 0 1 - coordDeriv 0 (fun w => S w 0 1) 0 := by
      rw [show (fun w => B w 0 1) = fun w => A w 0 * A w 1 - S w 0 1 from funext fun _ => by
          simp [B], s2_sb 0 ((dA 0).fun_mul (dA 1)) (dS 0 1), s2_ml 0 (dA 0) (dA 1)]
    rw [h1, h0, hTc]; simp only [Fin.sum_univ_three, hSe]
    simp only [Fin.isValue, ↓reduceIte, mul_one, Fin.reduceEq, mul_zero, sub_zero]; ring
  have hdPh : ∀ m a c, s2_pv m a c = -coordDeriv m (fun w => B w a c) 0 := fun m a c => by
    have h1 := s2_dp (E := E) (Real.contDiff_exp.contDiffAt.comp 0 (contDiffAt_const.mul hψ))
      (fun _ => (Real.exp_pos _).ne') m a c
    rw [s2_cg m (hPg.mono fun _ hw => hw a c), s2_c0, s2_cg m (hPg0.mono fun _ hw => hw a c)] at h1
    linarith
  have hC : cottonTensor h 0 0 0 1 = s2_pv 1 0 0 - s2_pv 0 0 1 := by
    simp [cottonTensor, christoffelSecond, christoffelFirst, h, hd1, hPh0, s2_p0]
  rw [hC, hdPh 1 0 0, hdPh 0 0 1] at hC1; linarith

section
open MeasureTheory Metric Set Filter Function Real
private alias s4a_ev := Filter.Eventually.of_forall
open Finset (univ range card_range sum_congr sum_le_sum mul_sum sum_neg_distrib sum_nonneg
  sum_range_succ single_le_sum sum_const sum_sub_distrib mem_univ)
open ENNReal (ofReal ofReal_pos ofReal_ne_top ofReal_lt_top ofReal_le_ofReal ofReal_mul
  toReal_ofReal toReal_mul toReal_sub_of_le mul_right_inj)
private lemma s4a_1 (d : ℕ) (t : ℝ) :
   (fun y : Fin d → ℝ => exp (-(t * ∑ i, y i ^ 2))) = fun y => ∏ i, exp (-t * y i ^ 2) := by
 ext y; rw [← exp_sum, mul_sum, ← sum_neg_distrib]
 exact congrArg exp (sum_congr rfl fun _ _ => by ring)
private lemma s4a_2 (d : ℕ) {t : ℝ} (ht : 0 < t) :
   (∫⁻ y : Fin d → ℝ, ofReal (exp (-(t * ∑ i, y i ^ 2)))) =
     ofReal (Real.pi ^ ((d : ℝ) / 2) * t ^ (-((d : ℝ) / 2))) := by
 have hi : Integrable (fun y : Fin d → ℝ => exp (-(t * ∑ i, y i ^ 2))) := by
   rw [s4a_1]
   exact Integrable.fintype_prod (f := fun _ : Fin d => fun x : ℝ => exp (-t * x ^ 2)) fun _ =>
     integrable_exp_neg_mul_sq ht
 rw [← ofReal_integral_eq_lintegral_ofReal hi
     (s4a_ev fun _ => (exp_pos _).le),
   s4a_1, integral_fintype_prod_volume_eq_pow (fun x : ℝ => exp (-t * x ^ 2)),
   Fintype.card_fin, integral_gaussian t, sqrt_div pi_nonneg, div_eq_mul_inv, mul_pow, inv_pow,
   sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_natCast, ← rpow_natCast, ← rpow_mul pi_nonneg,
   ← rpow_mul ht.le, ← rpow_neg ht.le]
 exact congrArg ofReal (by congr 2 <;> ring)
private lemma s4a_3 {q : ℝ} (hq : 0 < q) :
   (∫⁻ t : ℝ in Ioi 0, ofReal (t ^ (q - 1) * exp (-t))) = ofReal (Gamma q) := by
 have hi : IntegrableOn (fun t : ℝ => t ^ (q - 1) * exp (-t)) (Ioi 0) := by
   simpa [mul_comm] using GammaIntegral_convergent hq
 have hv := integral_rpow_mul_exp_neg_mul_Ioi hq zero_lt_one
 simp only [one_mul, div_one, one_rpow] at hv
 rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_mem measurableSet_Ioi).mono
   fun _ (ht : 0 < _) => mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le), hv]
private lemma s4a_4 (d : ℕ) {p : ℝ} (hp : (d : ℝ) / 2 < p) :
   (∫⁻ y : Fin d → ℝ, ofReal ((1 + ∑ i, y i ^ 2) ^ (-p))) =
     ofReal (Real.pi ^ ((d : ℝ) / 2) * Gamma (p - (d : ℝ) / 2) / Gamma p) := by
 have hp0 : 0 < p := lt_of_le_of_lt (by positivity) hp
 have hGp : 0 < Gamma p := Gamma_pos_of_pos hp0
 let μt := volume.restrict (Ioi (0 : ℝ))
 let K : ℝ → (Fin d → ℝ) → ENNReal := fun t y =>
   ofReal (t ^ (p - 1) * exp (-(1 + ∑ i, y i ^ 2) * t))
 have hKm : Measurable (uncurry K) := ENNReal.measurable_ofReal.comp
   ((measurable_fst.pow_const _).mul (measurable_exp.comp (((measurable_const.add
     (Finset.measurable_sum univ fun i _ =>
       ((measurable_pi_apply i).comp measurable_snd).pow_const 2)).neg).mul measurable_fst)))
 have hgs : ∀ y, (∫⁻ t, K t y ∂μt) =
     ofReal (Gamma p) * ofReal ((1 + ∑ i, y i ^ 2) ^ (-p)) := fun y => by
   set r := 1 + ∑ i, y i ^ 2
   have hr : 0 < r := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ => sq_nonneg (y i))
   have h0 := (integrable_indicator_iff measurableSet_Ioi).mpr (GammaIntegral_convergent hp0)
   have hi : IntegrableOn (fun t => t ^ (p - 1) * exp (-(r * t))) (Ioi 0) :=
     (integrable_indicator_iff measurableSet_Ioi).mp
       (((h0.comp_mul_left' hr.ne').const_mul (r ^ (1 - p))).congr
         (s4a_ev fun t => by
         by_cases ht : 0 < t
         · dsimp only []; rw [indicator_of_mem (mem_Ioi.mpr (mul_pos hr ht)),
             indicator_of_mem (mem_Ioi.mpr ht), mul_rpow hr.le ht.le]
           calc r ^ (1 - p) * (exp (-(r * t)) * (r ^ (p - 1) * t ^ (p - 1)))
               = r ^ (1 - p) * r ^ (p - 1) * (t ^ (p - 1) * exp (-(r * t))) := by ring
             _ = _ := by rw [← rpow_add hr, show 1 - p + (p - 1) = 0 by ring, rpow_zero, one_mul]
         · have hrt : ¬ 0 < r * t := fun h => ht ((mul_pos_iff_of_pos_left hr).mp h)
           dsimp only []; rw [indicator_of_notMem (show r * t ∉ Ioi 0 from hrt),
             indicator_of_notMem (show t ∉ Ioi 0 from ht), mul_zero]))
   rw [show (fun t => K t y) = fun t => ofReal (t ^ (p - 1) * exp (-(r * t))) by
       ext t; dsimp [K, r]; rw [neg_mul],
     ← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht =>
       mul_nonneg (rpow_nonneg ht.out.le _) (exp_pos _).le),
     integral_rpow_mul_exp_neg_mul_Ioi hp0 hr, one_div, inv_rpow hr.le, ← rpow_neg hr.le,
     mul_comm, ofReal_mul hGp.le]
 have hxs : ∀ᵐ t ∂μt, (∫⁻ y, K t y) =
     ofReal (Real.pi ^ ((d : ℝ) / 2)) * ofReal (t ^ (p - (d : ℝ) / 2 - 1) * exp (-t)) :=
   (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) => by
     simp_rw [show ∀ y : Fin d → ℝ, K t y = ofReal (t ^ (p - 1) * exp (-t)) *
         ofReal (exp (-(t * ∑ i, y i ^ 2))) from fun y => by
       dsimp [K]; rw [← ofReal_mul (mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le), mul_assoc,
         ← exp_add]; congr 3; ring]
     rw [lintegral_const_mul _ (by fun_prop), s4a_2 d ht,
       ← ofReal_mul (mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le),
       ← ofReal_mul (by positivity)]
     refine congrArg ofReal ?_
     calc t ^ (p - 1) * exp (-t) * (Real.pi ^ ((d : ℝ) / 2) * t ^ (-((d : ℝ) / 2)))
         = Real.pi ^ ((d : ℝ) / 2) * (t ^ (p - 1) * t ^ (-((d : ℝ) / 2)) * exp (-t)) := by ring
       _ = _ := by rw [← rpow_add ht]; congr 3; ring
 have hton := (lintegral_lintegral_swap (μ := μt) (ν := volume) hKm.aemeasurable).symm
 simp_rw [hgs] at hton
 rw [lintegral_const_mul _ (by fun_prop), lintegral_congr_ae hxs,
   lintegral_const_mul _ (by fun_prop), s4a_3 (sub_pos.mpr hp), ← ofReal_mul (by positivity),
   show ofReal (Real.pi ^ ((d : ℝ) / 2) * Gamma (p - (d : ℝ) / 2)) = ofReal (Gamma p) *
     ofReal (Real.pi ^ ((d : ℝ) / 2) * Gamma (p - (d : ℝ) / 2) / Gamma p) by
     rw [← ofReal_mul hGp.le, mul_div_cancel₀ _ hGp.ne']] at hton
 exact (mul_right_inj (ofReal_pos.mpr hGp).ne' ofReal_ne_top).mp (by simpa [mul_comm] using hton)
private lemma s4a_5 : ∀ d : ℕ, 1 ≤ d →
   Real.pi ^ ((d : ℝ) / 2) * Gamma ((d : ℝ) / 2) / Gamma (d : ℝ) =
     (2 : ℝ) ^ (1 - (d : ℝ)) * Real.pi ^ (((d : ℝ) + 1) / 2) / Gamma (((d : ℝ) + 1) / 2)
 | 0, hd => absurd hd (by omega)
 | 1, _ => by
   simp only [Nat.cast_one, sub_self, rpow_zero, one_mul, show ((1 : ℝ) + 1) / 2 = 1 by norm_num,
     Gamma_one, div_one, Gamma_one_half_eq, sqrt_eq_rpow]; rw [← rpow_add pi_pos]; norm_num
 | 2, _ => by
   have h2 : Gamma 2 = 1 := by
     rw [show (2 : ℝ) = 1 + 1 by norm_num, Gamma_add_one one_ne_zero, Gamma_one, mul_one]
   have h3 : Gamma (3 / 2) = 1 / 2 * Real.pi ^ (1 / 2 : ℝ) := by
     rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq,
       sqrt_eq_rpow]
   have : 0 < Real.pi ^ (1 / 2 : ℝ) := rpow_pos_of_pos pi_pos _
   simp only [Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num, rpow_one, Gamma_one, mul_one, h2,
     div_one, show (1 : ℝ) - 2 = -1 by norm_num, show ((2 : ℝ) + 1) / 2 = 3 / 2 by norm_num, h3,
     show Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.pi ^ (1 / 2 : ℝ) by
       rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add pi_pos, rpow_one],
     show (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 by norm_num]; field_simp
 | d + 3, _ => by
   have ih := s4a_5 (d + 1) (by omega)
   set m : ℝ := ((d + 1 : ℕ) : ℝ); have hm : 0 < m := by positivity
   have : Gamma m ≠ 0 := (Gamma_pos_of_pos hm).ne'
   have : Gamma ((m + 1) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
   rw [show ((d + 3 : ℕ) : ℝ) = m + 2 by dsimp [m]; push_cast; ring,
     show Real.pi ^ ((m + 2) / 2) = Real.pi ^ (m / 2) * Real.pi by
       rw [show (m + 2) / 2 = m / 2 + 1 by ring, rpow_add pi_pos, rpow_one],
     show Gamma ((m + 2) / 2) = m / 2 * Gamma (m / 2) by
       rw [show (m + 2) / 2 = m / 2 + 1 by ring, Gamma_add_one (by positivity)],
     show Gamma (m + 2) = (m + 1) * m * Gamma m by
       rw [show m + 2 = (m + 1) + 1 by ring, Gamma_add_one (by positivity),
         Gamma_add_one hm.ne', mul_assoc],
     show (2 : ℝ) ^ (1 - (m + 2)) = (2 : ℝ) ^ (1 - m) * (1 / 4 : ℝ) by
       rw [show 1 - (m + 2) = 1 - m + -2 by ring, rpow_add zero_lt_two]; norm_num,
     show Real.pi ^ ((m + 2 + 1) / 2) = Real.pi ^ ((m + 1) / 2) * Real.pi by
       rw [show (m + 2 + 1) / 2 = (m + 1) / 2 + 1 by ring, rpow_add pi_pos, rpow_one],
     show Gamma ((m + 2 + 1) / 2) = (m + 1) / 2 * Gamma ((m + 1) / 2) by
       rw [show (m + 2 + 1) / 2 = (m + 1) / 2 + 1 by ring, Gamma_add_one (by positivity)],
     show Real.pi ^ (m / 2) * Real.pi * (m / 2 * Gamma (m / 2)) / ((m + 1) * m * Gamma m) =
       Real.pi ^ (m / 2) * Gamma (m / 2) / Gamma m * (Real.pi / (2 * (m + 1))) by field_simp, ih]
   field_simp; ring
private lemma s4a_6 (d : ℕ) (r : ℝ) : MeasurableSet { y : Fin d → ℝ | ∑ i, y i ^ 2 < r } :=
 (isOpen_lt (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)
   continuous_const).measurableSet
private lemma s4a_7 (d : ℕ) (r : ℝ) : volume { y : Fin d → ℝ | ∑ i, y i ^ 2 < r } < ⊤ :=
 lt_of_le_of_lt (measure_mono (t := closedBall (0 : Fin d → ℝ) (sqrt (max r 0)))
   fun y (hy : ∑ i, y i ^ 2 < r) => by
     rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (sqrt_nonneg _)]
     intro i; rw [Real.norm_eq_abs, ← sqrt_sq_eq_abs]
     exact sqrt_le_sqrt ((single_le_sum (fun j _ => sq_nonneg (y j)) (mem_univ i)).trans
       (hy.le.trans (le_max_left r 0)))) (isCompact_closedBall _ _).measure_lt_top
private lemma s4a_8 (d : ℕ) {r : ℝ} (hr : 0 < r) :
   volume { y : Fin d → ℝ | ∑ i, y i ^ 2 < r ^ 2 } =
     ofReal (r ^ d) * volume { y : Fin d → ℝ | ∑ i, y i ^ 2 < 1 } := by
 let L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := r⁻¹ • LinearMap.id
 have hd : L.det = r⁻¹ ^ d := by simp [L]
 rw [show { y : Fin d → ℝ | ∑ i, y i ^ 2 < r ^ 2 } = L ⁻¹' { y | ∑ i, y i ^ 2 < 1 } by
     ext y; change (∑ i, y i ^ 2 < r ^ 2) ↔ ∑ i, (r⁻¹ * y i) ^ 2 < 1
     simp_rw [mul_pow, ← mul_sum, inv_pow]; rw [inv_mul_lt_iff₀ (pow_pos hr 2), mul_one],
   Measure.addHaar_preimage_linearMap volume (by rw [hd]; positivity), hd, inv_pow, inv_inv,
   abs_of_pos (pow_pos hr d)]
private lemma fin_ball_volume_toReal (d : ℕ) {r : ℝ} (hr : 0 < r) :
   (MeasureTheory.volume { y : Fin d → ℝ | ∑ i : Fin d, y i ^ 2 < r ^ 2 }).toReal =
     r ^ d * (MeasureTheory.volume { y : Fin d → ℝ | ∑ i : Fin d, y i ^ 2 < 1 }).toReal := by
 rw [s4a_8 d hr, toReal_mul, toReal_ofReal (pow_nonneg hr.le d)]
private lemma s4a_9 (d : ℕ) :
   (volume { y : Fin d → ℝ | ∑ i, y i ^ 2 < 1 }).toReal =
     Real.pi ^ ((d : ℝ) / 2) / Gamma ((d : ℝ) / 2 + 1) := by
 set B := { y : Fin d → ℝ | ∑ i, y i ^ 2 < 1 }
 let μt := volume.restrict (Ioi (0 : ℝ))
 let K : ℝ → (Fin d → ℝ) → ENNReal := fun t y =>
   indicator { s | ∑ i, y i ^ 2 < s } (fun s => ofReal (exp (-s))) t
 have hKm : Measurable (uncurry K) := Measurable.indicator
   (ENNReal.measurable_ofReal.comp (measurable_exp.comp measurable_fst.neg))
   (measurableSet_lt (Finset.measurable_sum univ fun i _ =>
     ((measurable_pi_apply i).comp measurable_snd).pow_const 2) measurable_fst)
 have hys : ∀ y, (∫⁻ t, K t y ∂μt) = ofReal (exp (-(1 * ∑ i, y i ^ 2))) := fun y => by
   set a := ∑ i, y i ^ 2
   dsimp only [K, μt]; rw [show { s | a < s } = Ioi a from rfl,
     lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
     Ioi_inter_Ioi, sup_eq_left.mpr (sum_nonneg fun i _ => sq_nonneg (y i)),
     ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi a)
       (s4a_ev fun _ => (exp_pos _).le), integral_exp_neg_Ioi, one_mul]
 have hts : ∀ᵐ t ∂μt, (∫⁻ y, K t y) = volume B * ofReal (t ^ ((d : ℝ) / 2) * exp (-t)) :=
   (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) => by
     rw [show (fun y => K t y) = indicator { y | ∑ i, y i ^ 2 < sqrt t ^ 2 }
         (fun _ => ofReal (exp (-t))) by
         ext y; dsimp [K]; rw [sq_sqrt ht.le]; by_cases h : ∑ i, y i ^ 2 < t <;>
           simp [indicator, h],
       lintegral_indicator_const (s4a_6 d _), s4a_8 d (sqrt_pos.mpr ht)]
     rw [show sqrt t ^ d = t ^ ((d : ℝ) / 2) by
         rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul ht.le]; congr 1; ring,
       ← mul_assoc, mul_comm (ofReal (exp (-t))), ← ofReal_mul (rpow_nonneg ht.le _),
       mul_comm _ (volume B)]
 have hton := (lintegral_lintegral_swap (μ := μt) (ν := volume) hKm.aemeasurable).symm
 simp_rw [hys] at hton
 have hdp : 0 < (d : ℝ) / 2 + 1 := by positivity
 have hG := s4a_3 hdp; rw [add_sub_cancel_right] at hG
 rw [s4a_2 d zero_lt_one, lintegral_congr_ae hts, lintegral_const_mul _ (by fun_prop), hG,
   one_rpow, mul_one] at hton
 have hGp := Gamma_pos_of_pos hdp; have hR := congrArg ENNReal.toReal hton
 rw [toReal_ofReal (by positivity), toReal_mul, toReal_ofReal hGp.le] at hR
 exact (eq_div_iff hGp.ne').mpr hR.symm
private lemma s4a_0 {d : ℕ} (hd : 1 ≤ d) :
   Tendsto (fun R : ℝ => (log R)⁻¹ * ∫ y : Fin d → ℝ in { y | ∑ i, y i ^ 2 < R ^ 2 },
       (1 + ∑ i, y i ^ 2) ^ (-((d : ℝ) / 2)))
     atTop (nhds (2 * Real.pi ^ ((d : ℝ) / 2) / Gamma ((d : ℝ) / 2))) := by
 set ω := (volume { y : Fin d → ℝ | ∑ i, y i ^ 2 < 1 }).toReal
 have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
 have hω : 0 < ω := by
   dsimp [ω]; rw [s4a_9]
   exact div_pos (rpow_pos_of_pos Real.pi_pos _) (Gamma_pos_of_pos (by positivity))
 have hdω : (d : ℝ) * ω = 2 * Real.pi ^ ((d : ℝ) / 2) / Gamma ((d : ℝ) / 2) := by
   have := (Gamma_pos_of_pos (show 0 < (d : ℝ) / 2 by positivity)).ne'
   dsimp [ω]; rw [s4a_9, Gamma_add_one (by positivity)]; field_simp
 rw [← hdω, Metric.tendsto_atTop]; intro ε hε
 let f : (Fin d → ℝ) → ℝ := fun y => (1 + ∑ i, y i ^ 2) ^ (-((d : ℝ) / 2))
 have hf0 : ∀ y, 0 ≤ f y := fun y =>
   rpow_nonneg (add_nonneg zero_le_one (sum_nonneg fun i _ => sq_nonneg (y i))) _
 have hf1 : ∀ y, f y ≤ 1 := fun y => rpow_le_one_of_one_le_of_nonpos
   (le_add_of_nonneg_right (sum_nonneg fun i _ => sq_nonneg (y i))) (by linarith)
 have hfc : Continuous f := Continuous.rpow_const
   (continuous_const.add (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)) fun y =>
     Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ => sq_nonneg (y i))).ne'
 have hfi : ∀ {s : Set (Fin d → ℝ)}, volume s < ⊤ → IntegrableOn f s := fun hs =>
   IntegrableOn.of_bound hs hfc.aestronglyMeasurable 1
     (s4a_ev fun y => (Real.norm_of_nonneg (hf0 y)).trans_le (hf1 y))
 have hsl : Tendsto (fun t : ℝ => ω * ((exp (t * d) - 1) / t))
     (nhdsWithin 0 (Ioi 0)) (nhds ((d : ℝ) * ω)) := by
   have h1 := (show HasDerivAt (fun t : ℝ => exp (t * d)) d 0 by
     simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (d : ℝ)).exp).tendsto_slope_zero_right
   simp only [zero_add, zero_mul, exp_zero, smul_eq_mul, inv_mul_eq_div] at h1
   simpa [mul_comm] using h1.const_mul ω
 have hc0 : Continuous (fun t : ℝ => exp (-(t * d))) := by fun_prop
 have hslo : Tendsto (fun t : ℝ => exp (-(t * d)) * (ω * ((exp (t * d) - 1) / t)))
     (nhdsWithin 0 (Ioi 0)) (nhds ((d : ℝ) * ω)) := by
   have h := (tendsto_nhdsWithin_of_tendsto_nhds
     (by simpa using (hc0.continuousAt (x := 0)).tendsto)).mul hsl
   rwa [one_mul] at h
 have hev := (hsl.eventually (ball_mem_nhds _ (half_pos hε))).and
   (hslo.eventually (ball_mem_nhds _ (half_pos hε)))
 rw [Filter.Eventually, mem_nhdsWithin_iff] at hev; obtain ⟨δ, hδ, hδs⟩ := hev
 set τ := δ / 2; have hτ : 0 < τ := half_pos hδ
 obtain ⟨hτh, hτl⟩ := hδs ⟨by
   rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ]; exact half_lt_self hδ, hτ⟩
 rw [Real.dist_eq] at hτh hτl
 set a := exp τ; have ha1 : 1 < a := one_lt_exp_iff.mpr hτ; have ha0 : 0 < a := exp_pos τ
 have had : a ^ d = exp (τ * d) := by rw [← exp_nat_mul, mul_comm]
 have had1 : 0 < a ^ d - 1 := sub_pos.mpr (one_lt_pow₀ ha1 (by omega))
 let S : ℕ → Set (Fin d → ℝ) := fun j =>
   { y | ∑ i, y i ^ 2 < (a ^ (j + 1)) ^ 2 } \ { y | ∑ i, y i ^ 2 < (a ^ j) ^ 2 }
 have hSm : ∀ j, MeasurableSet (S j) := fun _ => (s4a_6 d _).diff (s4a_6 d _)
 have hSf : ∀ j, volume (S j) < ⊤ := fun _ =>
   lt_of_le_of_lt (measure_mono sdiff_subset) (s4a_7 d _)
 have hsub : ∀ j : ℕ, { y : Fin d → ℝ | ∑ i, y i ^ 2 < (a ^ j) ^ 2 } ⊆
     { y | ∑ i, y i ^ 2 < (a ^ (j + 1)) ^ 2 } := fun j _ (hy : _ < _) =>
   hy.trans (pow_lt_pow_left₀ (pow_lt_pow_right₀ ha1 (Nat.lt_succ_self j)) (by positivity)
     (by norm_num))
 have hSv : ∀ j, (volume (S j)).toReal = ω * (a ^ d) ^ j * (a ^ d - 1) := fun j => by
   rw [measure_sdiff (hsub j) (s4a_6 d _).nullMeasurableSet (s4a_7 d _).ne,
     toReal_sub_of_le (measure_mono (hsub j)) (s4a_7 d _).ne,
     fin_ball_volume_toReal d (pow_pos ha0 (j + 1)), fin_ball_volume_toReal d (pow_pos ha0 j),
     ← pow_mul, ← pow_mul, mul_comm (j + 1) d, mul_comm j d, pow_mul, pow_mul, pow_succ]; ring
 have hshh : ∀ j, (∫ y in S j, f y) ≤ ω * (a ^ d - 1) := fun j => by
   have : (a ^ d) ^ j ≠ 0 := pow_ne_zero j (pow_pos ha0 d).ne'
   refine (setIntegral_mono_on (hfi (hSf j))
     (integrableOn_const (C := ((a ^ d) ^ j)⁻¹) (hSf j).ne) (hSm j)
     fun y hy => ?_).trans_eq (by
     rw [setIntegral_const, measureReal_def, smul_eq_mul, hSv j]; field_simp)
   have : (a ^ j) ^ 2 ≤ ∑ i, y i ^ 2 := not_lt.mp hy.2
   rw [show ((a ^ d) ^ j)⁻¹ = ((a ^ j) ^ 2) ^ (-((d : ℝ) / 2)) by
     rw [← rpow_natCast (a ^ j) 2, ← rpow_mul (by positivity),
       show ((2 : ℕ) : ℝ) * -((d : ℝ) / 2) = -(d : ℝ) by push_cast; ring,
       rpow_neg (by positivity), rpow_natCast, ← pow_mul, mul_comm d j, pow_mul]]
   exact rpow_le_rpow_of_nonpos (pow_pos (pow_pos ha0 j) 2) (by linarith) (by linarith)
 have hshl : ∀ j, (a ^ d)⁻¹ * (ω * (a ^ d - 1)) * (1 - d * (a ^ (-2 : ℝ)) ^ (j + 1)) ≤
     ∫ y in S j, f y := fun j => by
   have : (a ^ d) ^ j ≠ 0 := pow_ne_zero j (pow_pos ha0 d).ne'
   have : a ^ d ≠ 0 := (pow_pos ha0 d).ne'
   refine (le_of_eq (show _ = ∫ _ in S j,
       ((a ^ d) ^ (j + 1))⁻¹ * (1 - d * (a ^ (-2 : ℝ)) ^ (j + 1)) by
     rw [setIntegral_const, measureReal_def, smul_eq_mul, hSv j, pow_succ]
     field_simp; ring)).trans
     (setIntegral_mono_on (integrableOn_const (hSf j).ne) (hfi (hSf j)) (hSm j) fun y hy => ?_)
   set r := a ^ (j + 1); have hlt : ∑ i, y i ^ 2 < r ^ 2 := hy.1; have hr0 : 0 < r := pow_pos ha0 _
   set u := r ^ (-2 : ℝ); have hu0 : 0 < u := rpow_pos_of_pos hr0 _
   have hu1 : u ≤ 1 := rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ ha1.le) (by norm_num)
   have hb : 1 - d * u ≤ (1 + u) ^ (-((d : ℝ) / 2)) :=
     (show 1 - d * u ≤ (1 - u) ^ d by
       simpa [sub_eq_add_neg] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -u) d).trans
     ((pow_le_pow_left₀ (by linarith) (show 1 - u ≤ (1 + u)⁻¹ by
       rw [← one_div, le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg u]) d).trans
       (by rw [inv_pow, ← rpow_natCast, ← rpow_neg (by linarith)]
           exact rpow_le_rpow_of_exponent_le (by linarith) (by linarith)))
   rw [show ((a ^ d) ^ (j + 1))⁻¹ = (r ^ d)⁻¹ by simp [r, ← pow_mul, mul_comm (j + 1) d],
     show (a ^ (-2 : ℝ)) ^ (j + 1) = u by
       simp only [u, r, ← rpow_natCast, ← rpow_mul ha0.le, mul_comm]]
   refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans
     ((le_of_eq (?_ : _ = (1 + r ^ 2) ^ (-((d : ℝ) / 2)))).trans
       (rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)))
   rw [show 1 + r ^ 2 = r ^ 2 * (1 + u) by
       dsimp [u]; rw [mul_add, mul_one, ← rpow_natCast r 2, ← rpow_add hr0]; norm_num; ring,
     mul_rpow (by positivity) (by positivity), ← rpow_natCast r 2, ← rpow_mul hr0.le,
     show ((2 : ℕ) : ℝ) * -((d : ℝ) / 2) = -(d : ℝ) by push_cast; ring,
     rpow_neg hr0.le, rpow_natCast]
 have hsum : ∀ k, (∫ y in { y | ∑ i, y i ^ 2 < (a ^ k) ^ 2 }, f y) =
     (∫ y in { y | ∑ i, y i ^ 2 < 1 }, f y) + ∑ j ∈ range k, ∫ y in S j, f y := fun k => by
   induction k with
   | zero => simp
   | succ m ih =>
     rw [← union_sdiff_cancel (hsub m), setIntegral_union disjoint_sdiff_self_right (hSm m)
       (hfi (s4a_7 d _)) (hfi (hSf m)), ih, sum_range_succ, add_assoc]
 set q := a ^ (-2 : ℝ); have hq0 : 0 < q := rpow_pos_of_pos ha0 _
 have hq1 : q < 1 := rpow_lt_one_of_one_lt_of_neg ha1 (by norm_num)
 set Ch := ω + ω * (a ^ d - 1); set Cl := (a ^ d)⁻¹ * (ω * (a ^ d - 1)) * (1 + d / (1 - q))
 set Cm := max Ch Cl + 1
 refine ⟨exp (max 1 (2 * Cm / ε)), fun R hR => ?_⟩
 have hlg : max 1 (2 * Cm / ε) ≤ log R := by
   rw [← log_exp (max 1 (2 * Cm / ε))]; exact log_le_log (exp_pos _) hR
 have hlp : 0 < log R := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlg)
 have herr : Cm / log R ≤ ε / 2 := by
   have : 0 < Cm := by positivity
   rw [div_le_div_iff₀ hlp zero_lt_two]
   linarith [(div_le_iff₀ hε).mp ((le_max_right _ _).trans hlg)]
 set k := Nat.floor (log R / τ)
 have hkle : (k : ℝ) ≤ log R / τ := Nat.floor_le (div_nonneg hlp.le hτ.le)
 have hkgt : log R / τ - 1 < k := Nat.sub_one_lt_floor _
 have hRp : 0 < R := (exp_pos _).trans_le hR
 have hak : a ^ k ≤ R := by
   rw [← exp_nat_mul, ← exp_log hRp]; exact exp_le_exp.mpr (by linarith [(le_div_iff₀ hτ).mp hkle])
 have hRk : R ≤ a ^ (k + 1) := by
   rw [← exp_nat_mul, ← exp_log hRp]; refine exp_le_exp.mpr ?_
   have := (div_lt_iff₀ hτ).mp (show log R / τ < k + 1 by linarith); push_cast; linarith
 have hIh : (∫ y in { y | ∑ i, y i ^ 2 < R ^ 2 }, f y) ≤ log R / τ * (ω * (a ^ d - 1)) + Ch := by
   refine (setIntegral_mono_set (hfi (s4a_7 d _)) (s4a_ev hf0)
     (s4a_ev fun _ (hy : _ < _) =>
       hy.trans_le (pow_le_pow_left₀ hRp.le hRk 2))).trans ?_
   rw [hsum (k + 1)]
   refine (add_le_add ((setIntegral_mono_on (hfi (s4a_7 d 1))
     (integrableOn_const (C := (1 : ℝ)) (s4a_7 d 1).ne) (s4a_6 d 1)
       fun y _ => hf1 y).trans_eq (by simp [measureReal_def]; rfl))
     (sum_le_sum fun j _ => hshh j)).trans ?_
   simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
   have := mul_le_mul_of_nonneg_right hkle (show 0 ≤ ω * (a ^ d - 1) by positivity)
   dsimp [Ch]; linarith
 have hIl : log R / τ * ((a ^ d)⁻¹ * (ω * (a ^ d - 1))) - Cl ≤
     ∫ y in { y | ∑ i, y i ^ 2 < R ^ 2 }, f y := by
   have hqs : ∑ j ∈ range k, q ^ (j + 1) ≤ 1 / (1 - q) := by
     have h1 : ∑ j ∈ range k, q ^ (j + 1) ≤ ∑ j ∈ range k, q ^ j := sum_le_sum fun j _ => by
       rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hq0.le j) hq1.le
     rw [geom_sum_eq hq1.ne, show (q ^ k - 1) / (q - 1) = (1 - q ^ k) / (1 - q) by
       rw [← neg_div_neg_eq]; congr 1 <;> ring] at h1
     exact h1.trans (div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0.le k]) (by linarith))
   set c₀ := (a ^ d)⁻¹ * (ω * (a ^ d - 1)); have hc₀ : 0 < c₀ := by positivity
   calc log R / τ * c₀ - Cl = (log R / τ - 1) * c₀ - c₀ * (d * (1 / (1 - q))) := by
         dsimp [Cl, c₀]; ring
     _ ≤ k * c₀ - c₀ * (d * ∑ j ∈ range k, q ^ (j + 1)) :=
         sub_le_sub (mul_le_mul_of_nonneg_right hkgt.le hc₀.le)
           (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqs hdp.le) hc₀.le)
     _ = ∑ j ∈ range k, c₀ * (1 - d * q ^ (j + 1)) := by
         simp_rw [mul_sub, mul_one, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
           ← mul_sum]
     _ ≤ ∫ y in { y | ∑ i, y i ^ 2 < (a ^ k) ^ 2 }, f y := by
         rw [hsum k]; exact le_add_of_nonneg_of_le
           (setIntegral_nonneg (s4a_6 d 1) fun y _ => hf0 y) (sum_le_sum fun j _ => hshl j)
     _ ≤ _ := setIntegral_mono_set (hfi (s4a_7 d _)) (s4a_ev hf0)
         (s4a_ev fun _ (hy : _ < _) =>
           hy.trans_le (pow_le_pow_left₀ (by positivity) hak 2))
 have hhi' : (log R)⁻¹ * (∫ y in { y | ∑ i, y i ^ 2 < R ^ 2 }, f y) ≤
     ω * ((exp (τ * d) - 1) / τ) + Ch / log R :=
   (mul_le_mul_of_nonneg_left hIh (inv_nonneg.mpr hlp.le)).trans
     (le_of_eq (by rw [mul_add, ← had]; field_simp))
 have hlo' := (le_of_eq (show exp (-(τ * d)) * (ω * ((exp (τ * d) - 1) / τ)) - Cl / log R = _ by
   rw [mul_sub, exp_neg, ← had]; field_simp)).trans
     (mul_le_mul_of_nonneg_left hIl (inv_nonneg.mpr hlp.le))
 have : Ch / log R < ε / 2 :=
   (div_lt_div_of_pos_right (by dsimp [Cm]; linarith [le_max_left Ch Cl]) hlp).trans_le herr
 have : Cl / log R < ε / 2 :=
   (div_lt_div_of_pos_right (by dsimp [Cm]; linarith [le_max_right Ch Cl]) hlp).trans_le herr
 rw [Real.dist_eq, abs_lt]; constructor <;> linarith [(abs_lt.mp hτl).1, (abs_lt.mp hτh).2]
/-- Exact closed-form Fubini-Gaussian evaluation of the stereographic Beta integral
`∫_{ℝ^d} (1 + ‖y‖^2)^(-p) dy = π^(d/2) Γ(p - d/2) / Γ(p)` for all `d ≥ 1` and `p > d/2`, its
conformal-dimension (`p = d`) Legendre-duplication identity, and the critical (`p = d/2`)
logarithmic asymptotic `lim_{R → ∞} (log R)⁻¹ ∫_{‖y‖ < R} (1 + ‖y‖^2)^(-d/2) dy = 2
π^(d/2)/Γ(d/2)`. -/
theorem integral_one_add_norm_sq_rpow {d : ℕ} (hd : 1 ≤ d) :
    (∀ p : ℝ, (d : ℝ) / 2 < p →
      MeasureTheory.Integrable (fun y : Fin d → ℝ => (1 + ∑ i : Fin d, y i ^ 2) ^ (-p)) ∧
        (∫ y : Fin d → ℝ, (1 + ∑ i : Fin d, y i ^ 2) ^ (-p)) =
          Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (p - (d : ℝ) / 2) / Real.Gamma p) ∧
    (∫ y : Fin d → ℝ, (1 + ∑ i : Fin d, y i ^ 2) ^ (-(d : ℝ))) =
      (2 : ℝ) ^ (1 - (d : ℝ)) * Real.pi ^ (((d : ℝ) + 1) / 2) /
        Real.Gamma (((d : ℝ) + 1) / 2) ∧
    Filter.Tendsto
      (fun R : ℝ => (Real.log R)⁻¹ *
        ∫ y : Fin d → ℝ in { y | ∑ i : Fin d, y i ^ 2 < R ^ 2 },
          (1 + ∑ i : Fin d, y i ^ 2) ^ (-((d : ℝ) / 2)))
      Filter.atTop
      (nhds (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2))) := by
  have hm : ∀ p : ℝ, (d : ℝ) / 2 < p →
      Integrable (fun y : Fin d → ℝ => (1 + ∑ i, y i ^ 2) ^ (-p)) ∧
        (∫ y : Fin d → ℝ, (1 + ∑ i, y i ^ 2) ^ (-p)) =
          Real.pi ^ ((d : ℝ) / 2) * Gamma (p - (d : ℝ) / 2) / Gamma p := fun p hp => by
    have hnn : ∀ y : Fin d → ℝ, 0 ≤ (1 + ∑ i, y i ^ 2) ^ (-p) := fun y =>
      rpow_nonneg (add_nonneg zero_le_one (sum_nonneg fun i _ => sq_nonneg (y i))) _
    have hi : Integrable (fun y : Fin d → ℝ => (1 + ∑ i, y i ^ 2) ^ (-p)) :=
      ⟨(Continuous.rpow_const (continuous_const.add (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).pow 2)) fun y =>
          Or.inl (add_pos_of_pos_of_nonneg zero_lt_one
            (sum_nonneg fun i _ => sq_nonneg (y i))).ne').aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_ofReal (s4a_ev hnn), s4a_4 d hp]
        exact ofReal_lt_top⟩
    refine ⟨hi, ?_⟩
    have hv := s4a_4 d hp
    rw [← ofReal_integral_eq_lintegral_ofReal hi (s4a_ev hnn)] at hv
    have htr := congrArg ENNReal.toReal hv
    rwa [toReal_ofReal (integral_nonneg hnn), toReal_ofReal (div_nonneg
      (mul_nonneg (by positivity) (Gamma_pos_of_pos (sub_pos.mpr hp)).le)
      (Gamma_pos_of_pos (lt_of_le_of_lt (by positivity) hp)).le)] at htr
  have hdg : (d : ℝ) / 2 < d := by linarith [show (0 : ℝ) < d from Nat.cast_pos.mpr (by omega)]
  exact ⟨hm, by rw [(hm d hdg).2, show (d : ℝ) - d / 2 = d / 2 by ring, s4a_5 d hd],
    s4a_0 hd⟩

end

section
open MeasureTheory Filter Finset Matrix Real ENNReal Metric Function
open LinearMap (toMatrix' toMatrix'_apply)
open ContinuousLinearMap (apply)
open Filter.Eventually (of_forall)
open scoped Matrix
private abbrev s3_7 : ℕ∞ := ⊤
private lemma s3_6 {a : ℕ∞} : (a : WithTop ℕ∞) ≤ (s3_7 : WithTop ℕ∞) :=
  WithTop.coe_le_coe.mpr le_top
private abbrev s3_V (d : ℕ) := Fin d → ℝ
private abbrev s3_M (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
private abbrev s3_H (d : ℕ) := HalfSpace d
private noncomputable abbrev s3_Q := ENNReal.ofReal
private noncomputable abbrev s3_0 {d : ℕ} := @posDefRpow d
private noncomputable abbrev s3_1 {d : ℕ} := @distToCO d
private noncomputable abbrev s3_p {d : ℕ} (i : Fin d) :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i
private noncomputable abbrev s3_J {d : ℕ} (L : s3_V d →L[ℝ] s3_V d) := toMatrix' L.toLinearMap
private noncomputable abbrev s3_8 {d : ℕ} (F : s3_V d → s3_V d) (u : s3_V d) :=
  s3_J (fderiv ℝ F u)
private noncomputable abbrev s3_4 {d : ℕ} (M : s3_M d) := (toLin' M).toContinuousLinearMap
private alias s3_cc := continuous_const
private alias s3_rc := Real.rpow_natCast
private alias s3_ma := Matrix.mul_assoc
private alias s3_cm := continuous_matrix
private alias s3_cr := chartRep_apply_of_mem
private alias s3_tl := LinearMap.toMatrix'_toLin'
private alias s3_ct := LinearMap.coe_toContinuousLinearMap
private alias s3_dv := div_le_div_of_nonneg_right
private alias s3_ca := continuous_apply
private alias s3_bm := s4a_6
private alias s3_bt := s4a_7
private noncomputable abbrev s3_cp := @Classical.propDecidable
private alias s3_ml := mul_le_mul_of_nonneg_left
private alias s3_mr := mul_le_mul_of_nonneg_right
private alias s3_em := eventually_of_mem
private lemma tendsto_log_div_rpow_pos {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (fun x : ℝ => Real.log x / x ^ α) Filter.atTop (nhds 0) := by
 refine squeeze_zero' ((eventually_ge_atTop 1).mono fun x hx =>
     div_nonneg (log_nonneg hx) (rpow_nonneg (zero_le_one.trans hx) _))
   ((eventually_gt_atTop 0).mono fun x hx => ?_)
   (by simpa using (tendsto_rpow_neg_atTop (half_pos hα)).const_mul (2 / α))
 have hl : log (x ^ (α / 2)) ≤ x ^ (α / 2) := (log_le_sub_one_of_pos (rpow_pos_of_pos hx _)).trans
   (by linarith)
 rw [log_rpow hx] at hl
 refine (s3_dv (show log x ≤ 2 / α * x ^ (α / 2) by
     rw [div_mul_eq_mul_div, le_div_iff₀ hα]; linarith)
   (rpow_nonneg hx.le _)).trans_eq ?_
 rw [mul_div_assoc, ← rpow_sub hx]; congr 2; ring
private lemma s3_a {d : ℕ} (hd : 1 ≤ d) {G H : s3_M d} (hG : G.PosDef) (hH : H.PosDef) (A : s3_M d)
   : 0 ≤ s3_1 G H A :=
 (distToCO_basic_properties hd hG hH A 0).1
private lemma s3_b {d : ℕ} (hd : 1 ≤ d) {G H : s3_M d} (hG : G.PosDef) (hH : H.PosDef) {c : ℝ} (hc :
   0 < c) (A : s3_M d) :
   s3_1 G H (c • A) = c * s3_1 G H A :=
 (distToCO_basic_properties hd hG hH A 0).2.2.2.1 c hc
private lemma s3_c {d : ℕ} (hd : 1 ≤ d) {G H : s3_M d} (hG : G.PosDef) (hH : H.PosDef) {a b : ℝ} (ha
   : 0 < a) (hb : 0 < b)
   (A : s3_M d) :
   s3_1 ((a ^ 2) • G) ((b ^ 2) • H) A = (b / a) * s3_1 G H A :=
 (distToCO_basic_properties hd hG hH A 0).2.2.2.2.1 a b ha hb
private lemma s3_d {d : ℕ} (hd : 1 ≤ d) {G H : s3_M d} (hG : G.PosDef) (hH : H.PosDef) (A : s3_M d)
   :
   s3_1 G H A = 0 ↔ A = 0 ∨ A ∈ ConformalMatrices G H :=
 (distToCO_basic_properties hd hG hH A 0).2.2.2.2.2
private lemma s3_e {d : ℕ} {A B : s3_M d} (h : B * A = 1) : Injective A.mulVec := fun _ _ h0 => by
 simpa [mulVec_mulVec, h] using congrArg B.mulVec h0
private lemma s3_f {d : ℕ} (u : s3_V d) : 0 ≤ ∑ k, u k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
private lemma s3_g {d : ℕ} (u : s3_V d) : 0 < 1 + ∑ k, u k ^ 2 := add_pos_of_pos_of_nonneg one_pos
 (s3_f u)
private lemma s3_h (d : ℕ) : Continuous (fun u : s3_V d => ∑ k, u k ^ 2) := continuous_finsetSum _
 fun k _ => (s3_ca k).pow 2
private lemma s3_i {d : ℕ} (r : ℝ) : IsOpen { u : s3_V d | ∑ k, u k ^ 2 < r } := isOpen_lt (s3_h d)
 s3_cc
private lemma s3_j (d : ℕ) : ContDiff ℝ s3_7 (fun u : s3_V d => ∑ k, u k ^ 2) := ContDiff.sum fun k
 _ => (contDiff_apply ℝ ℝ k).pow 2
private lemma s3_k {d : ℕ} {u : s3_V d} (hu : ∑ k, u k ^ 2 ≤ 1) : u ∈ closedBall (0 : s3_V d) 1 :=
   by
 rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
 refine fun i => (norm_eq_abs (u i)).trans_le (abs_le.mpr ?_)
 have := (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ i)).trans hu
 exact ⟨by nlinarith, by nlinarith⟩
private lemma s3_l {d : ℕ} {f : s3_V d → ℝ} (hf : Continuous f) : ∃ M : ℝ, 0 < M ∧ ∀ u : s3_V d, ∑
   k, u k ^ 2 ≤ 1 → f u ≤ M := by
 obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : s3_V d) 1).exists_isMaxOn ⟨0, mem_closedBall_self
   zero_le_one⟩ hf.continuousOn
 exact ⟨|f z| + 1, by positivity, fun u hu => (hz (s3_k hu)).trans
   ((le_abs_self _).trans ((lt_add_one _).le))⟩
private lemma s3_m {d : ℕ} {F : s3_V d → s3_V d} (hF : ContDiff ℝ s3_7 F) : Continuous (fun u
   => s3_8 F u) :=
 s3_cm fun i j => (s3_ca i).comp ((apply ℝ (s3_V d) (Pi.single j 1)).continuous.comp
     (hF.continuous_fderiv (by simp)))
private lemma s3_n {d : ℕ} {A B : s3_M d} (h : A * B = 1) (M : s3_M d) : Bᵀ * (Aᵀ * M * A) * B = M
   := by
 have ht : Bᵀ * Aᵀ = 1 := by rw [← transpose_mul, h, transpose_one]
 simp only [← s3_ma, ht, Matrix.one_mul]; rw [s3_ma, h, Matrix.mul_one]
private lemma s3_o {d : ℕ} (u : s3_V d) : HasFDerivAt (fun w : s3_V d => ∑ k, w k ^ 2) (∑ k, (2 * u
     k) • s3_p k)
     u := by
 have h := HasFDerivAt.sum (u := univ) fun k (_ : k ∈ univ) =>
   ((s3_p k).hasFDerivAt (x := u)).pow 2
 exact (show HasFDerivAt (fun w : s3_V d => ∑ k, w k ^ 2) _ u by
   simpa [sum_fn] using h).congr_fderiv (by ext v; simp [smul_eq_mul, mul_assoc])
private lemma s3_q {d : ℕ} (μ : ℝ) (u : s3_V d) : s3_8 (fun v : s3_V d => μ • v) u = μ • (1 : s3_M
     d) := by
 dsimp only [s3_8]; rw [(show HasFDerivAt (fun v : s3_V d => μ • v) _ u from (hasFDerivAt_id
   u).const_smul μ).fderiv]
 ext i j; by_cases h : i = j <;> simp [toMatrix'_apply, one_apply, h]
private lemma s3_r {d : ℕ} {q : ℝ} (hq : 0 ≤ q) (r : ℝ) : IntegrableOn (fun y : s3_V d
   => (1 + ∑ k, y k ^ 2) ^ (-q)) { y | ∑ k, y k ^ 2 < r } :=
 IntegrableOn.of_bound (s3_bt d r) ((Continuous.rpow_const (s3_cc.add (s3_h d)) fun y
     => Or.inl (s3_g y).ne').aestronglyMeasurable) 1
   (of_forall fun y => by
     rw [norm_of_nonneg (rpow_nonneg (s3_g y).le _)]
     exact rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (s3_f y)) (neg_nonpos.mpr hq))
private lemma integral_comp_smul_fin {d : ℕ} {a : ℝ} (ha : 0 < a) (f : (Fin d → ℝ) → ℝ) :
    (∫ y : Fin d → ℝ, f (a • y)) = a ^ (-(d : ℝ)) * ∫ u : Fin d → ℝ, f u := by
 have h2 : ∀ {b : ℝ}, 0 < b → Measure.map (fun y : s3_V d => b • y) volume = s3_Q (b ^ (-(d : ℝ)))
     • volume := fun {b} hb => by
   let L : (s3_V d) →ₗ[ℝ] (s3_V d) := b • LinearMap.id; have h1 : L.det = b ^ d := by simp [L]
   ext s hs; rw [show (fun y : s3_V d => b • y) = L from rfl, Measure.map_apply
     L.continuous_of_finiteDimensional.measurable hs,
     Measure.smul_apply, smul_eq_mul,
     Measure.addHaar_preimage_linearMap volume (h1 ▸ (pow_pos hb d).ne'),
     h1, abs_of_pos (inv_pos.mpr (pow_pos hb d)), rpow_neg hb.le, s3_rc]
 by_cases h0 : AEStronglyMeasurable f volume
 · have hi := integral_map (f := f) (φ := fun y : s3_V d => a • y) (continuous_const_smul
     a).aemeasurable (by rw [h2 ha]; exact h0.smul_measure _)
   rwa [h2 ha, integral_smul_measure, toReal_ofReal (by positivity), smul_eq_mul, eq_comm] at hi
 · rw [integral_undef (f := f) fun h => h0 h.1, integral_undef (f := fun y => f (a • y)) fun h =>
   h0 ((h.1.comp_quasiMeasurePreserving ⟨(continuous_const_smul a⁻¹).measurable, (h2 (inv_pos.mpr
       ha)).symm ▸ Measure.smul_absolutelyContinuous⟩).congr
       (of_forall fun u => show f (a • (a⁻¹ • u)) = f u from congrArg f (smul_inv_smul₀ ha.ne'
         u))), mul_zero]
end

/-- The closed unit `d`-sphere `S^d = {x ∈ ℝ^{d+1} : ∑_{i=0}^d x_i^2 = 1}`. -/
abbrev UnitSphere (d : ℕ) : Type :=
  { x : Fin (d + 1) → ℝ // ∑ i : Fin (d + 1), x i ^ 2 = 1 }

instance instCompactSpaceUnitSphere (d : ℕ) : CompactSpace (UnitSphere d) :=
  isCompact_iff_compactSpace.mp
    ((isCompact_univ_pi fun _ : Fin (d + 1) =>
      (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1))).of_isClosed_subset
      (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).pow 2)
        continuous_const)
      fun x (hx : ∑ i : Fin (d + 1), x i ^ 2 = 1) i _ =>
        abs_le_of_sq_le_sq'
          ((Finset.single_le_sum (fun k _ => sq_nonneg (x k))
            (Finset.mem_univ i)).trans (hx.trans (one_pow 2).symm).le) zero_le_one)

section
open Finset Matrix
private abbrev s3_S (d : ℕ) := UnitSphere d
private abbrev s3_O (d : ℕ) := OrientedRiemannianStructure d (s3_S d)
private abbrev s3_C (d : ℕ) := OpenPartialHomeomorph (s3_S d) (s3_H d)
private noncomputable abbrev s3_Y {d : ℕ} := @pointwiseDistortion d (s3_S d) (s3_S d) _ _ _ _
private noncomputable abbrev s3_T {d : ℕ} := @localJacobian d (s3_S d) (s3_S d) _ _
private lemma s3_9 {d : ℕ} (e : s3_C d) {x : s3_S d} (h : x ∈ e.source) : e x ∈ e.target :=
  OpenPartialHomeomorph.map_source e h
private lemma s3_o0 {d : ℕ} {c : ℝ} : IsOpen { x : s3_S d | x.1 0 ≠ c } :=
  isOpen_ne_fun ((continuous_apply 0).comp continuous_subtype_val) continuous_const
private lemma s3_s {d : ℕ} (x : s3_S d) (i : Fin (d + 1)) : |x.1 i| ≤ 1 := abs_le_of_sq_le_sq
 ((single_le_sum (fun k _ => sq_nonneg (x.1 k)) (mem_univ i)).trans (x.2.trans (one_pow
   2).symm).le) zero_le_one
private lemma s3_t {d : ℕ} (x : s3_S d) : ∑ i : Fin d, x.1 i.succ ^ 2 = 1 - x.1 0 ^ 2 := by
 have h := x.2; rw [Fin.sum_univ_succ] at h; linarith
end

/-- South pole `S = (-1, 0, ..., 0) ∈ S^d`, the origin of `stereoSouthChart d`. -/
noncomputable def southPole (d : ℕ) : UnitSphere d :=
  ⟨fun i => @ite ℝ (i = 0) (Classical.propDecidable _) (-1) 0,
   (Finset.sum_eq_single (0 : Fin (d + 1))
     (fun _ _ hj => (congrArg (· ^ 2) (if_neg hj)).trans (zero_pow (Nat.succ_ne_zero 1)))
     (fun h => (h (Finset.mem_univ 0)).elim)).trans
     ((congrArg (· ^ 2) (if_pos rfl)).trans neg_one_sq)⟩

/-- North pole `N = (1, 0, ..., 0) ∈ S^d`, the origin of `stereoNorthChart d`. -/
noncomputable def northPole (d : ℕ) : UnitSphere d :=
  ⟨fun i => @ite ℝ (i = 0) (Classical.propDecidable _) 1 0,
   (Finset.sum_eq_single (0 : Fin (d + 1))
     (fun _ _ hj => (congrArg (· ^ 2) (if_neg hj)).trans (zero_pow (Nat.succ_ne_zero 1)))
     (fun h => (h (Finset.mem_univ 0)).elim)).trans
     ((congrArg (· ^ 2) (if_pos rfl)).trans (one_pow 2))⟩

section
open MeasureTheory Filter Finset Matrix Real ENNReal
open LinearMap (det_toLin')
open Set (MapsTo LeftInvOn RightInvOn)
open ContinuousLinearMap (proj_apply)
open Fin (cases_zero cases_succ succ_ne_zero)
open scoped Matrix
private lemma unitSphere_eq_northPole_iff {d : ℕ} (x : UnitSphere d) :
    x = northPole d ↔ x.1 0 = 1 := by
 refine ⟨fun h => by simp [h, northPole], fun h0 => Subtype.ext (funext fun i => ?_)⟩
 refine Fin.cases (by simp [northPole, h0]) (fun j => ?_) i
 have ht := s3_t x; rw [h0, one_pow, sub_self] at ht
 have hj := (sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp ht j (mem_univ j)
 simp [northPole, succ_ne_zero, sq_eq_zero_iff.mp hj]
private alias s3_un := unitSphere_eq_northPole_iff
private noncomputable def s3_orientSign {d : ℕ} (i : Fin d) : ℝ :=
  if i.1 = 0 then -1 else 1
private lemma s3_u {d : ℕ} (i : Fin d) : s3_orientSign i ^ 2 = 1 := by
 unfold s3_orientSign; split_ifs <;> norm_num
private noncomputable def rawSouth {d : ℕ} (x : UnitSphere d) : Fin d → ℝ :=
  fun i => x.1 i.succ / (1 - x.1 0)
private noncomputable def rawNorth {d : ℕ} (x : UnitSphere d) : Fin d → ℝ :=
  fun i => s3_orientSign i * x.1 i.succ / (1 + x.1 0)
private lemma s3_rawSouthInv_mem {d : ℕ} (u : s3_V d) : ∑ i : Fin (d + 1), (Fin.cases ((∑ k, u k ^ 2
     - 1) / (1 + ∑ k, u k ^ 2)) (fun j : Fin d
       => 2 * u j / (1 + ∑ k, u k ^ 2)) i : ℝ) ^ 2 = 1 := by
 have := (s3_g u).ne'; rw [Fin.sum_univ_succ]; simp only [cases_zero, cases_succ, div_pow, mul_pow]
 rw [← Finset.sum_div, ← mul_sum]; field_simp; ring
private lemma s3_rawNorthInv_mem {d : ℕ} (w : s3_V d) : ∑ i : Fin (d + 1), (Fin.cases ((1 - ∑ k, w k
   ^ 2) / (1 + ∑ k, w k ^ 2)) (fun j : Fin d
     => 2 * s3_orientSign j * w j / (1 + ∑ k, w k ^ 2)) i : ℝ) ^ 2 = 1 := by
 have := (s3_g w).ne'; rw [Fin.sum_univ_succ]
 simp only [cases_zero, cases_succ, div_pow, mul_pow, s3_u, mul_one]
 rw [← Finset.sum_div, ← mul_sum]; field_simp; ring
private noncomputable def southPt {d : ℕ} (u : Fin d → ℝ) : UnitSphere d :=
  ⟨Fin.cases ((∑ k : Fin d, u k ^ 2 - 1) / (1 + ∑ k : Fin d, u k ^ 2))
    (fun j => 2 * u j / (1 + ∑ k : Fin d, u k ^ 2)), s3_rawSouthInv_mem u⟩
private noncomputable def s3_northPt {d : ℕ} (w : Fin d → ℝ) : UnitSphere d :=
  ⟨Fin.cases ((1 - ∑ k : Fin d, w k ^ 2) / (1 + ∑ k : Fin d, w k ^ 2))
    (fun j => 2 * s3_orientSign j * w j / (1 + ∑ k : Fin d, w k ^ 2)), s3_rawNorthInv_mem w⟩
private lemma s3_v (d : ℕ) : Continuous (southPt (d := d)) := Continuous.subtype_mk (continuous_pi
 fun i => Fin.cases (Continuous.div (by fun_prop) (by fun_prop) fun u => (s3_g u).ne') (fun _
   => Continuous.div (by fun_prop) (by fun_prop) fun u => (s3_g u).ne') i) _
private lemma s3_w (d : ℕ) : Continuous (s3_northPt (d := d)) := Continuous.subtype_mk
 (continuous_pi fun i => Fin.cases (Continuous.div (by fun_prop) (by fun_prop) fun w
   => (s3_g w).ne')
   (fun _ => Continuous.div (by fun_prop) (by fun_prop) fun w => (s3_g w).ne') i) _
private lemma southPt_zero (d : ℕ) : southPt (0 : Fin d → ℝ) = southPole d :=
 Subtype.ext (funext fun i => Fin.cases (by simp [southPt, southPole]) (fun _
   => by simp [southPt, southPole, succ_ne_zero]) i)
private lemma s3_x {d : ℕ} (i : Fin (d + 1)) : Continuous fun x : s3_S d => x.1 i := (s3_ca i).comp
 continuous_subtype_val
private lemma rawSouth_southPt {d : ℕ} (u : Fin d → ℝ) :
    (southPt u).1 0 ≠ 1 ∧ rawSouth (southPt u) = u := by
 have hs := s3_g u; have := hs.ne'
 have hm : 1 - (southPt u).1 0 = 2 / (1 + ∑ k, u k ^ 2) := by
   change 1 - _ / _ = _; field_simp; ring
 exact ⟨fun h => by linarith [show (0 : ℝ) < 2 / (1 + ∑ k, u k ^ 2) by positivity],
   funext fun i => by dsimp [rawSouth]; rw [hm]; change 2 * u i / _ / _ = u i; field_simp⟩
private alias s3_rs := rawSouth_southPt
private lemma southPt_rawSouth {d : ℕ} {x : UnitSphere d} (hx : x.1 0 ≠ 1) :
    southPt (rawSouth x) = x := by
 have h0 : 1 - x.1 0 ≠ 0 := sub_ne_zero.mpr hx.symm
 have hs : ∑ k, rawSouth x k ^ 2 = (1 + x.1 0) / (1 - x.1 0) := by
   simp only [rawSouth, div_pow]; rw [← Finset.sum_div, s3_t]; field_simp; ring
 have h1 : 1 + ∑ k, rawSouth x k ^ 2 = 2 / (1 - x.1 0) := by rw [hs]; field_simp; ring
 exact Subtype.ext (funext fun i => Fin.cases
   (by change (_ - 1) / _ = _; rw [h1, hs]; field_simp; ring)
   (fun j => by change 2 * rawSouth x j / _ = _; rw [h1]; dsimp [rawSouth]; field_simp) i)
private alias s3_sr := southPt_rawSouth
private lemma rawNorth_northPt {d : ℕ} (w : Fin d → ℝ) :
    (s3_northPt w).1 0 ≠ -1 ∧ rawNorth (s3_northPt w) = w := by
 have hs := s3_g w; have := hs.ne'
 have hp : 1 + (s3_northPt w).1 0 = 2 / (1 + ∑ k, w k ^ 2) := by
   change 1 + _ / _ = _; field_simp; ring
 exact ⟨fun h => by linarith [show (0 : ℝ) < 2 / (1 + ∑ k, w k ^ 2) by positivity],
   funext fun i => by
     dsimp [rawNorth]; rw [hp]; change s3_orientSign i * (2 * s3_orientSign i * w i / _) / _ = w i
     field_simp; linear_combination w i * s3_u i⟩
private alias s3_rn := rawNorth_northPt
private lemma s3_y {d : ℕ} {x : s3_S d} (hx : x.1 0 ≠ -1) : s3_northPt (rawNorth x) = x := by
 have h0 : 1 + x.1 0 ≠ 0 := fun h => hx (by linarith)
 have hs : ∑ k, rawNorth x k ^ 2 = (1 - x.1 0) / (1 + x.1 0) := by
   simp only [rawNorth,div_pow,mul_pow,s3_u,one_mul]; rw [← Finset.sum_div,s3_t]; field_simp; ring
 have h1 : 1 + ∑ k, rawNorth x k ^ 2 = 2 / (1 + x.1 0) := by rw [hs]; field_simp; ring
 exact Subtype.ext (funext fun i => Fin.cases
   (by change (1 - _) / _ = _; rw [h1, hs]; field_simp; ring) (fun j => by
     change 2 * s3_orientSign j * rawNorth x j / _ = _; rw [h1]; dsimp [rawNorth]; field_simp
     linear_combination x.1 j.succ * s3_u j) i)
private lemma s3_z {d : ℕ} {x : s3_S d} (hx : x.1 0 ≠ 1) : ContinuousAt (rawSouth (d := d)) x :=
 continuousAt_pi.mpr fun j => (s3_x j.succ).continuousAt.div (s3_cc.sub (s3_x 0)).continuousAt
   (sub_ne_zero.mpr hx.symm)
private lemma s3_aa {d : ℕ} {x : s3_S d} (hx : x.1 0 ≠ -1) : ContinuousAt (rawNorth (d := d)) x :=
 continuousAt_pi.mpr fun j => (s3_cc.mul (s3_x j.succ)).continuousAt.div (s3_cc.add (s3_x
   0)).continuousAt fun h => hx (by linarith)
private lemma s3_connectedSpace_unitSphere (d : ℕ) [NeZero d] : ConnectedSpace (s3_S d) := by
 let e0 : s3_V d := Pi.single ⟨0, NeZero.pos d⟩ 1
 have hu : (Set.univ : Set (s3_S d)) = Set.range southPt ∪ Set.range s3_northPt := Set.ext fun x
   => ⟨fun _ => if h : x.1 0 = 1 then Or.inr ⟨_, s3_y (by linarith)⟩
     else Or.inl ⟨_, s3_sr h⟩, fun _ => trivial⟩
 refine @ConnectedSpace.mk _ _ ⟨hu ▸ (isPreconnected_range (s3_v d)).union' ⟨southPt e0, ⟨e0, rfl⟩,
   _, s3_y ?_⟩
   (isPreconnected_range (s3_w d))⟩ ⟨southPole d⟩
 change (∑ k, e0 k ^ 2 - 1) / (1 + ∑ k, e0 k ^ 2) ≠ -1
 rw [show ∑ k, e0 k ^ 2 = 1 by simp [e0, Pi.single_apply]]; norm_num
private instance instConnectedSpaceUnitSphere (d : ℕ) [NeZero d] :
    ConnectedSpace (UnitSphere d) :=
  s3_connectedSpace_unitSphere d
private noncomputable def expShift {d : ℕ} (u : Fin d → ℝ) : Fin d → ℝ :=
  fun i => @ite ℝ (i.1 = 0) (Classical.propDecidable _) (Real.exp (u i)) (u i)
private noncomputable def logUnshift {d : ℕ} (v : Fin d → ℝ) : Fin d → ℝ :=
  fun i => @ite ℝ (i.1 = 0) (Classical.propDecidable _) (Real.log (v i)) (v i)
private def PosHalfSpace (d : ℕ) : Set (Fin d → ℝ) :=
  { v | ∀ i : Fin d, i.1 = 0 → 0 < v i }
private noncomputable abbrev s3_E {d : ℕ} := @expShift d
private noncomputable abbrev s3_L {d : ℕ} := @logUnshift d
private abbrev s3_P (d : ℕ) := PosHalfSpace d
private noncomputable abbrev s3_W {d : ℕ} := @s3_northPt d
private noncomputable abbrev s3_Z {d : ℕ} := @s3_orientSign d
private noncomputable abbrev s3_3 (d : ℕ) := northPole d
private lemma expShift_mem_pos {d : ℕ} (u : Fin d → ℝ) : expShift u ∈ PosHalfSpace d :=
 fun i hi => by simp [expShift, hi, exp_pos]
private lemma s3_expShift_mem_half {d : ℕ} (u : s3_V d) : s3_E u ∈ s3_H d := fun i hi
 => (expShift_mem_pos u i hi).le
private lemma logUnshift_expShift {d : ℕ} (u : Fin d → ℝ) : logUnshift (expShift u) = u := by
 ext i; by_cases hi : i.1 = 0 <;> simp [expShift, logUnshift, hi]
private lemma s3_2 {d : ℕ} (u : s3_V d) : s3_L (s3_E u) = u := logUnshift_expShift u
private lemma s3_ab {d : ℕ} {v : s3_V d} (hv : v ∈ s3_P d) : s3_E (s3_L v) = v := by
 ext i; by_cases hi : i.1 = 0
 · simp [expShift, logUnshift, hi, exp_log (hv i hi)]
 · simp [expShift, logUnshift, hi]
private lemma s3_ac (d : ℕ) : s3_W (0 : s3_V d) = s3_3 d := Subtype.ext (funext fun i
 => Fin.cases (by simp [s3_W, s3_northPt, s3_3, northPole]) (fun _
   => by simp [s3_W, s3_northPt, s3_3, northPole, succ_ne_zero]) i)
private lemma isOpen_posHalfSpace (d : ℕ) : IsOpen (PosHalfSpace d) :=
 show IsOpen (s3_P d) from if hd : 0 < d then
   (Set.ext fun _ => ⟨fun h => h ⟨0, hd⟩ rfl, fun h i hi => (Fin.ext hi : i = ⟨0, hd⟩) ▸ h⟩ : s3_P
     d = { v : s3_V d | (0 : ℝ) < v ⟨0, hd⟩ }).symm ▸
     isOpen_lt s3_cc (s3_ca _)
 else
   (Set.ext fun _ => ⟨fun _ => trivial, fun _ i => (hd i.pos).elim⟩ : s3_P d = Set.univ).symm ▸
     isOpen_univ
private alias s3_ep := expShift_mem_pos
private lemma s3_pn {d : ℕ} (u : s3_V d) : s3_P d ∈ nhds (s3_E u) :=
  (isOpen_posHalfSpace d).mem_nhds (s3_ep u)
private noncomputable def expShiftJac {d : ℕ} (u : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i => if i.1 = 0 then Real.exp (u i) else 1
private noncomputable def expShiftJacInv {d : ℕ} (u : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i => if i.1 = 0 then Real.exp (-u i) else 1
private noncomputable abbrev s3_F {d : ℕ} := @expShiftJac d
private noncomputable abbrev s3_G {d : ℕ} := @expShiftJacInv d
private lemma expShiftJac_mul_inv {d : ℕ} (u : Fin d → ℝ) :
    expShiftJac u * expShiftJacInv u = 1 ∧ expShiftJacInv u * expShiftJac u = 1 := by
 have h1 : ∀ a : ℝ, exp a * exp (-a) = 1 := fun a => by
   rw [← exp_add, add_neg_cancel, exp_zero]
 have hm : s3_F u * s3_G u = 1 := by
   ext i j; by_cases h0 : i = j
   · subst h0; by_cases hi : i.1 = 0 <;> simp [expShiftJac, expShiftJacInv, hi, h1]
   · simp [expShiftJac, expShiftJacInv, h0]
 exact ⟨hm, mul_eq_one_comm.mpr hm⟩
private alias s3_ej := expShiftJac_mul_inv
private lemma s3_ad {d : ℕ} (u : s3_V d) (A : s3_M d) : (s3_F u)ᵀ * ((s3_G u)ᵀ * A * s3_G u) * s3_F
     u = A ∧
   (s3_G u)ᵀ * ((s3_F u)ᵀ * A * s3_F u) * s3_G u = A :=
 ⟨s3_n (s3_ej u).2 A, s3_n (s3_ej u).1 A⟩
private lemma s3_ae {d : ℕ} (hd : 1 ≤ d) (u : s3_V d) : (s3_F u).det = exp (u ⟨0, hd⟩) ∧ (s3_G
   u).det = exp (-u ⟨0, hd⟩) ∧
   0 < (s3_F u).det ∧ 0 < (s3_G u).det := by
 have h0 : ∀ f : s3_V d, (diagonal fun i : Fin d => if i.1 = 0 then f i else 1).det = f ⟨0, hd⟩ :=
     fun f => by
   rw [det_diagonal, prod_eq_single ⟨0, hd⟩ (fun j _ hj
     => if_neg fun h => hj (Fin.ext h)) fun h => (h (mem_univ _)).elim]; simp
 exact ⟨h0 _, h0 fun i => exp (-u i), (h0 _).symm ▸ exp_pos _, (h0 fun i
   => exp (-u i)).symm ▸ exp_pos _⟩
private lemma s3_af (d : ℕ) : ContDiff ℝ s3_7 (s3_E (d := d)) := contDiff_pi.mpr fun i => by
   by_cases hi : i.1 = 0 <;> simp only [expShift, hi, ↓reduceIte] <;> fun_prop
private lemma s3_ag {d : ℕ} {F : s3_V d → s3_V d} {L : (s3_V d) →L[ℝ] (s3_V d)} {u : s3_V d}
   (h : ∀ i, HasFDerivAt (fun w => F w i) ((s3_p i).comp L) u) :
   HasFDerivAt F L u :=
 (show L = ContinuousLinearMap.pi fun i =>
   (s3_p i).comp L by ext; rfl) ▸
   hasFDerivAt_pi.mpr h
private lemma s3_ah {d : ℕ} (u : s3_V d) : HasFDerivAt (s3_E (d := d)) (s3_4 (s3_F u)) u := s3_ag
 fun i => by
   by_cases hi : i.1 = 0
   · simp only [expShift, if_pos hi]
     exact ((s3_p i).hasFDerivAt.exp).congr_fderiv
       (by ext; simp [expShiftJac, mulVec_diagonal, hi, mul_comm])
   · simp only [expShift, if_neg hi]
     exact ((s3_p i).hasFDerivAt).congr_fderiv (by ext; simp [expShiftJac, mulVec_diagonal, hi])
private lemma contDiffAt_logUnshift {d : ℕ} {v : Fin d → ℝ} (hv : v ∈ PosHalfSpace d) :
    ContDiffAt ℝ (⊤ : ℕ∞) (logUnshift (d := d)) v :=
 contDiffAt_pi.mpr fun i => by
   simp only [logUnshift]; split_ifs with hi
   · exact (contDiff_apply ℝ ℝ i).contDiffAt.log (hv i hi).ne'
   · exact (contDiff_apply ℝ ℝ i).contDiffAt
private alias s3_cl := contDiffAt_logUnshift
private lemma s3_ai {d : ℕ} {v : s3_V d} (hv : v ∈ s3_P d) : HasFDerivAt (s3_L (d := d)) (s3_4 (s3_G
     (s3_L v))) v :=
 s3_ag fun i => by
   by_cases hi : i.1 = 0
   · simp only [logUnshift, if_pos hi]
     exact (((s3_p i).hasFDerivAt).log (hv i hi).ne').congr_fderiv (by
         ext; simp [expShiftJacInv, mulVec_diagonal, logUnshift, hi, exp_neg, exp_log (hv i hi),
           mul_comm])
   · simp only [logUnshift, if_neg hi]
     exact ((s3_p i).hasFDerivAt).congr_fderiv (by ext; simp [expShiftJacInv, mulVec_diagonal, hi])
private lemma conjugated_fderiv_eq {d : ℕ} {F : (Fin d → ℝ) → (Fin d → ℝ)} {u : Fin d → ℝ}
    {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hev : g =ᶠ[nhds (expShift u)] fun v => expShift (F (logUnshift v)))
    (hF : ContDiffAt ℝ (⊤ : ℕ∞) F u) :
    ContDiffWithinAt ℝ (⊤ : ℕ∞) g (HalfSpace d) (expShift u) ∧
    fderivWithin ℝ g (HalfSpace d) (expShift u) =
      (Matrix.toLin' (expShiftJac (F u) *
        LinearMap.toMatrix' (fderiv ℝ F u).toLinearMap * expShiftJacInv u)).toContinuousLinearMap ∧
    LinearMap.toMatrix' (fderivWithin ℝ g (HalfSpace d) (expShift u)).toLinearMap =
      expShiftJac (F u) * LinearMap.toMatrix' (fderiv ℝ F u).toLinearMap * expShiftJacInv u := by
 have h0 := s3_ep u; have h3 := s3_2 u
 have h1 : ContDiffAt ℝ s3_7 g (s3_E u) := ((s3_af d).contDiffAt.comp (s3_E u) ((h3.symm ▸ hF).comp
     (s3_E u) (s3_cl h0))).congr_of_eventuallyEq hev
 have h2 : fderivWithin ℝ g (s3_H d) (s3_E u) = (s3_4 (s3_F (F u) * s3_8 F u * s3_G u)) := by
   rw [fderivWithin_eq_fderiv (uniqueDiffOn_halfSpace d _ (s3_expShift_mem_half u))
       (h1.differentiableAt (by simp)),
     (((show HasFDerivAt (s3_E (d := d)) _ (F (s3_L (s3_E u))) from h3.symm ▸ s3_ah (F u)).comp
       (s3_E u)
       ((h3.symm ▸ (hF.differentiableAt (by simp)).hasFDerivAt).comp (s3_E u) (s3_ai
         h0))).congr_of_eventuallyEq hev).fderiv, h3]
   ext; simp [toLin'_apply, toLin'_toMatrix']
 exact ⟨h1.contDiffWithinAt, h2, h2.symm ▸ s3_tl _⟩
private def s3_aj {d : ℕ} (c : ℝ) (raw : s3_S d → s3_V d) (pt : s3_V d → s3_S d) : Prop :=
 let f : s3_S d → s3_H d := fun x => ⟨s3_E (raw x), s3_expShift_mem_half _⟩
 let g : s3_H d → s3_S d := fun v => pt (s3_L v.1)
 let S : Set (s3_S d) := { x | x.1 0 ≠ c }; let T : Set (s3_H d) := { v | v.1 ∈ s3_P d }
 MapsTo f S T ∧ MapsTo g T S ∧ LeftInvOn g f S ∧ RightInvOn g f T ∧ IsOpen S ∧ IsOpen T ∧
   ContinuousOn f S ∧ ContinuousOn g T
private lemma s3_ak {d : ℕ} (c : ℝ) (raw : s3_S d → s3_V d) (pt : s3_V d → s3_S d) (h4 : ∀ u, (pt
   u).1 0 ≠ c ∧ raw (pt u) = u)
   (h5 : ∀ {x}, x.1 0 ≠ c → pt (raw x) = x)
   (h0 : ∀ {x}, x.1 0 ≠ c → ContinuousAt raw x) (h1 : Continuous pt) :
   s3_aj c raw pt := by
 refine ⟨fun _ _ => s3_ep _, fun _ _ => (h4 _).1, fun _ hx => by dsimp; rw [s3_2]; exact h5 hx,
   fun _ hv => Subtype.ext (by dsimp; rw [(h4 _).2, s3_ab hv]),
   isOpen_ne_fun ((s3_ca 0).comp continuous_subtype_val) s3_cc,
   (isOpen_posHalfSpace d).preimage continuous_subtype_val, ?_,
   h1.comp_continuousOn fun _ hv => ((s3_cl hv).continuousAt.comp
     continuous_subtype_val.continuousAt).continuousWithinAt⟩
 have hc : ContinuousOn (fun x => s3_E (raw x)) { x | x.1 0 ≠ c } := fun _ hx =>
   ((s3_af d).continuous.continuousAt.comp (h0 hx)).continuousWithinAt
 rw [continuousOn_iff_continuous_domRestrict] at hc ⊢
 exact hc.subtype_mk fun _ => s3_expShift_mem_half _
private lemma s3_stereoSouth_proofs (d : ℕ) : s3_aj (d := d) 1 rawSouth southPt := s3_ak 1 rawSouth
 southPt s3_rs s3_sr s3_z (s3_v d)
private lemma s3_stereoNorth_proofs (d : ℕ) : s3_aj (d := d) (-1) rawNorth s3_W := s3_ak (-1)
 rawNorth s3_W s3_rn s3_y s3_aa (s3_w d)
private noncomputable def stereoSouthChart (d : ℕ) :
    OpenPartialHomeomorph (UnitSphere d) (HalfSpace d) where
  toFun x := ⟨expShift (rawSouth x), s3_expShift_mem_half _⟩
  invFun v := southPt (logUnshift v.1)
  source := { x | x.1 0 ≠ 1 }
  target := { v | v.1 ∈ PosHalfSpace d }
  map_source' := (s3_stereoSouth_proofs d).1
  map_target' := (s3_stereoSouth_proofs d).2.1
  left_inv' := (s3_stereoSouth_proofs d).2.2.1
  right_inv' := (s3_stereoSouth_proofs d).2.2.2.1
  open_source := (s3_stereoSouth_proofs d).2.2.2.2.1
  open_target := (s3_stereoSouth_proofs d).2.2.2.2.2.1
  continuousOn_toFun := (s3_stereoSouth_proofs d).2.2.2.2.2.2.1
  continuousOn_invFun := (s3_stereoSouth_proofs d).2.2.2.2.2.2.2
private noncomputable def stereoNorthChart (d : ℕ) :
    OpenPartialHomeomorph (UnitSphere d) (HalfSpace d) where
  toFun x := ⟨expShift (rawNorth x), s3_expShift_mem_half _⟩
  invFun v := s3_northPt (logUnshift v.1)
  source := { x | x.1 0 ≠ -1 }
  target := { v | v.1 ∈ PosHalfSpace d }
  map_source' := (s3_stereoNorth_proofs d).1
  map_target' := (s3_stereoNorth_proofs d).2.1
  left_inv' := (s3_stereoNorth_proofs d).2.2.1
  right_inv' := (s3_stereoNorth_proofs d).2.2.2.1
  open_source := (s3_stereoNorth_proofs d).2.2.2.2.1
  open_target := (s3_stereoNorth_proofs d).2.2.2.2.2.1
  continuousOn_toFun := (s3_stereoNorth_proofs d).2.2.2.2.2.2.1
  continuousOn_invFun := (s3_stereoNorth_proofs d).2.2.2.2.2.2.2
private lemma s3_al (d : ℕ) : stereoSouthChart d ≠ stereoNorthChart d := fun h => by
 have hs : southPole d ∈ (stereoSouthChart d).source := show (southPole d).1 0 ≠ 1
   by simp only [southPole, ↓reduceIte]; norm_num
 rw [h] at hs; exact hs (by simp [southPole])
private def s3_hasStereo (d : ℕ)
    (gM : OrientedRiemannianStructure d (UnitSphere d)) : Prop :=
  gM.charts = {stereoSouthChart d, stereoNorthChart d}
private noncomputable def rawInvMap {d : ℕ} (u : Fin d → ℝ) : Fin d → ℝ :=
  fun i => s3_orientSign i * u i / (∑ k : Fin d, u k ^ 2)
private noncomputable def rawInvOrth {d : ℕ} (u : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j =>
    s3_orientSign i * ((if i = j then (1 : ℝ) else 0) - 2 * u i * u j / (∑ k : Fin d, u k ^ 2))
private noncomputable def rawInvJac {d : ℕ} (u : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (∑ k : Fin d, u k ^ 2)⁻¹ • rawInvOrth u
private noncomputable abbrev s3_U (d : ℕ) := stereoSouthChart d
private noncomputable abbrev s3_N (d : ℕ) := stereoNorthChart d
private abbrev s3_A (d : ℕ) := s3_hasStereo d
private noncomputable abbrev s3_I {d : ℕ} := @rawInvMap d
private noncomputable abbrev s3_K {d : ℕ} := @rawInvJac d
private noncomputable abbrev s3_B {d : ℕ} := @rawInvOrth d
private lemma normSq_pos_of_ne_zero {d : ℕ} {u : Fin d → ℝ} (hu : u ≠ 0) :
    0 < ∑ k : Fin d, u k ^ 2 := by
 by_contra hle
 have h0 := (sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (u k)).mp (le_antisymm (le_of_not_gt
   hle) (s3_f u))
 exact hu (funext fun k => sq_eq_zero_iff.mp (h0 k (mem_univ k)))
private alias s3_np := normSq_pos_of_ne_zero
private lemma rawInvMap_props {d : ℕ} (hd : 1 ≤ d) {u : Fin d → ℝ} (hu : u ≠ 0) :
    let s := ∑ k : Fin d, u k ^ 2
    ∑ k : Fin d, rawInvMap u k ^ 2 = s⁻¹ ∧
    rawInvMap u ≠ 0 ∧
    rawInvMap (rawInvMap u) = u ∧
    rawNorth (southPt u) = rawInvMap u ∧
    rawSouth (s3_northPt u) = rawInvMap u ∧
    s3_northPt (rawInvMap u) = southPt u ∧
    (rawInvOrth u).transpose * rawInvOrth u = 1 ∧
    (rawInvOrth u).det = 1 ∧
    rawInvOrth (rawInvMap u) * rawInvOrth u = 1 ∧
    (rawInvJac u).det = s ^ (-(d : ℝ)) ∧
    0 < (rawInvJac u).det ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (rawInvMap (d := d)) u ∧
    HasFDerivAt (rawInvMap (d := d)) (Matrix.toLin' (rawInvJac u)).toContinuousLinearMap u := by
 intro s; have hs : 0 < s := s3_np hu; have hr := hs.ne'; have h7 : 0 < 1 + s := by linarith
 have h4 : ∑ k, s3_I u k ^ 2 = s⁻¹ := by
   simp only [s3_I, rawInvMap, div_pow, mul_pow, s3_u, one_mul]; rw [← Finset.sum_div]
   change s / s ^ 2 = s⁻¹; field_simp
 have hn : s3_I u ≠ 0 := fun h => hs.ne' (by simpa [h] using h4.symm)
 have h5 : s3_I (s3_I u) = u := funext fun i => by
   change s3_Z i * s3_I u i / ∑ k, s3_I u k ^ 2 = u i
   rw [h4]; change s3_Z i * (s3_Z i * u i / s) / s⁻¹ = u i
   field_simp; linear_combination u i * s3_u i
 have ho : rawNorth (southPt u) = s3_I u := funext fun i => by
   change s3_Z i * (2 * u i / (1 + s)) / (1 + (s - 1) / (1 + s)) = s3_Z i * u i / s
   rw [one_add_div h7.ne', show 1 + s + (s - 1) = 2 * s by ring, mul_div_assoc',
     div_div_div_cancel_right₀ h7.ne', mul_left_comm, mul_div_mul_left _ _ two_ne_zero]
 have hp : rawSouth (s3_W u) = s3_I u := funext fun i => by
   change (2 * s3_Z i * u i / (1 + s)) / (1 - (1 - s) / (1 + s)) = s3_Z i * u i / s
   rw [one_sub_div h7.ne', show 1 + s - (1 - s) = 2 * s by ring, mul_assoc,
     div_div_div_cancel_right₀ h7.ne', mul_div_mul_left _ _ two_ne_zero]
 have h6 : s3_W (s3_I u) = southPt u := ho ▸ s3_y fun h => by
     have := (div_eq_iff h7.ne').mp (show (s - 1) / (1 + s) = -1 from h); linarith
 let D : s3_M d := diagonal s3_Z
 let HM : s3_V d → s3_M d := fun v => of fun i j =>
   (if i = j then (1 : ℝ) else 0) - 2 * v i * v j / ∑ k, v k ^ 2
 have hl : s3_B u = D * HM u := by ext i j; simp [rawInvOrth, D, HM, diagonal_mul]
 have h9 : ∀ {v : s3_V d}, v ≠ 0 → (HM v)ᵀ * HM v = 1 := fun {v} hv => by
   have hx := (s3_np hv).ne'
   ext a b; simp only [HM, mul_apply, transpose_apply, of_apply, one_apply, sub_mul, mul_sub,
     sum_sub_distrib, ite_mul, mul_ite, one_mul,
     mul_one, zero_mul, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
   rw [show (∑ k, 2 * v k * v a / (∑ j, v j ^ 2) * (2 * v k * v b / ∑ j, v j ^ 2)) = 4 * v a * v b
     / (∑ j, v j ^ 2) ^ 2 * ∑ j, v j ^ 2 by
     rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]
   by_cases h : a = b
   · subst h; simp only [↓reduceIte]; field_simp; ring
   · simp only [h, Ne.symm h, ↓reduceIte]; field_simp; ring
 have h8 : Dᵀ * D = 1 := by
   ext a b; by_cases h : a = b
   · subst h; simp [D, ← sq, s3_u]
   · simp [D, h]
 have h3 : (s3_B u)ᵀ * s3_B u = 1 := by
   rw [hl, transpose_mul, s3_ma, ← s3_ma Dᵀ, h8, Matrix.one_mul, h9 hu]
 let i0 : Fin d := ⟨0, hd⟩; let e0 : s3_V d := Pi.single i0 1
 have hi : ∀ f : s3_V d, (∀ j ≠ i0, f j = 1) → (diagonal f).det = f i0 := fun f hf => by
   rw [det_diagonal, prod_eq_single i0 (fun j _ => hf j) fun h => (h (mem_univ _)).elim]
 have hk : ∑ k, e0 k ^ 2 = 1 := by simp [e0, Pi.single_apply]
 have hb : (HM e0).det = -1 := by
   rw [show HM e0 = diagonal fun i => if i = i0 then -1 else 1 by
     ext i j; by_cases h : i = j
     · subst h; by_cases h0 : i = i0
       · rw [show HM e0 i i = 1 - 2 * 1 * 1 / 1 by simp [HM, hk, e0, h0], diagonal_apply_eq,
           if_pos h0]; norm_num
       · simp [HM, hk, e0, h0]
     · by_cases h1 : i = i0 <;> by_cases h2 : j = i0 <;> simp_all [HM, e0, Pi.single_apply], hi _
       fun _ h => if_neg h, if_pos rfl]
 have ha : (HM u).det = -1 := by
   by_cases hc : ∃ c : ℝ, u = c • e0
   · rcases hc with ⟨c, rfl⟩; have : c ≠ 0 := fun h => hu (by simp [h])
     exact (congrArg Matrix.det (Matrix.ext fun i j => by
       simp only [HM, of_apply, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, hk, mul_one,
         div_one]; field_simp)).trans hb
   · let q : ℝ → s3_V d := fun t => (1 - t) • e0 + t • u
     have hy : ∀ t, q t ≠ 0 := fun t ht => if h0 : t = 0 then
         by simpa [q, h0, e0] using congrFun ht i0
       else hc ⟨-(1 - t) / t, funext fun i => by
         have h2 : (1 - t) * e0 i + t * u i = 0 := congrFun ht i
         simp only [Pi.smul_apply, smul_eq_mul]; field_simp; linarith⟩
     refine (orthogonal_det_eq_one_or_neg_one (h9 hu)).resolve_left fun h1 => ?_
     obtain ⟨t, -, hw⟩ := intermediate_value_Icc (f := fun t => (HM (q t)).det) zero_le_one
       (Continuous.matrix_det (s3_cm fun i j => s3_cc.sub (have : Continuous q := by fun_prop
         Continuous.div (by fun_prop) (by fun_prop) fun t => (s3_np (hy t)).ne'))).continuousOn
       (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by norm_num [q, hb], by norm_num [q, h1]⟩)
     rcases orthogonal_det_eq_one_or_neg_one (h9 (hy t)) with h | h <;> linarith
 have hg : (s3_B u).det = 1 := by
   rw [hl, det_mul, hi s3_Z fun j hj => if_neg fun h => hj (Fin.ext h), ha]
   simp [s3_orientSign, i0]
 have hh : s3_B (s3_I u) * s3_B u = 1 := (congrArg (· * s3_B u) (Matrix.ext fun i j => by
     have hq : s3_Z i * s3_Z i = 1 := by simpa [sq] using s3_u i
     dsimp only [s3_Z] at hq
     simp only [rawInvOrth, transpose_apply, of_apply, h4, show 2 * s3_I u i * s3_I u j / s⁻¹ =
         2 * s3_Z i * s3_Z j * (u i * u j / s) by simp only [s3_I, rawInvMap, s]; field_simp]
     simp only [s3_Z] at *
     by_cases h : i = j
     · subst h; simp only [↓reduceIte]; linear_combination -(2 * s3_Z i * (u i * u i / s)) * hq
     · simp only [h, Ne.symm h, ↓reduceIte, zero_sub, mul_neg]
       linear_combination -(2 * s3_Z j * (u i * u j / s)) * hq)).trans h3
 have he : (s3_K u).det = s ^ (-(d : ℝ)) := by
   rw [s3_K, rawInvJac, Matrix.det_smul, Fintype.card_fin, hg, mul_one, inv_pow, ← s3_rc,
     ← rpow_neg hs.le]
 have hm : HasFDerivAt (s3_I (d := d)) (s3_4 (s3_K u)) u := s3_ag fun i => by
   have h1 : HasFDerivAt (fun w : s3_V d => s3_Z i * w i) (s3_Z i • s3_p i) u := (s3_p
     i).hasFDerivAt.const_mul _
   have h2 : HasFDerivAt (fun w : s3_V d => (∑ k, w k ^ 2)⁻¹) (-(s ^ 2)⁻¹ • ∑ k, (2 * u k) • s3_p
       k) u :=
     (hasDerivAt_inv hr).comp_hasFDerivAt u (s3_o u)
   simpa only [s3_I, rawInvMap, div_eq_mul_inv, Pi.mul_def] using (h1.mul h2).congr_fderiv
     (ContinuousLinearMap.ext fun h => by
     have h0 : (s3_p i).comp (s3_4 (s3_K u)) h = s⁻¹ * (s3_Z i * h i - s3_Z i * u i / s * ∑ k, 2 *
         u k * h k) := by
       change (s3_K u).mulVec h i = _
       dsimp only [s3_K, rawInvJac, rawInvOrth, s3_Z, mulVec, dotProduct]
       simp only [Matrix.smul_apply, of_apply, smul_eq_mul, mul_sub, sub_mul, sum_sub_distrib,
         mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq,
         mem_univ, ↓reduceIte, mul_sum, s]
       rw [mul_assoc]; congr 1; exact sum_congr rfl fun _ _ => by ring
     have : ∑ k, u k ^ 2 ≠ 0 := hr
     rw [h0]; simp only [_root_.add_apply, _root_.smul_apply, _root_.sum_apply, s3_p, proj_apply,
       smul_eq_mul, s3_Z, s]; field_simp; ring)
 exact ⟨h4, hn, h5, ho, hp, h6, h3, hg, hh, he, he ▸ rpow_pos_of_pos hs _, contDiffAt_pi.mpr fun i
   => (contDiffAt_const.mul (contDiff_apply ℝ ℝ i).contDiffAt).div ((s3_j d).contDiffAt (x := u))
     hr, hm⟩
private alias s3_rp := rawInvMap_props
private lemma s3_am {d : ℕ} (hd : 1 ≤ d) {u : s3_V d} (hu : u ≠ 0) : 0 < (s3_K u).det ∧ ContDiffAt ℝ
   s3_7 (s3_I (d := d)) u ∧
   HasFDerivAt (s3_I (d := d)) (s3_4 (s3_K u)) u :=
 (s3_rp hd hu).2.2.2.2.2.2.2.2.2.2
private lemma s3_an {d : ℕ} (e : s3_C d) (ht : e.target = { v | v.1 ∈ s3_P d }) {x : s3_S d} (hx : x
   ∈ e.source) :
   ContDiffWithinAt ℝ s3_7 (chartRep e e id) (s3_H d) (e x).1 :=
 (contDiffAt_id.congr_of_eventuallyEq (s3_em ((isOpen_posHalfSpace d).mem_nhds (by
     have hm := s3_9 e hx; rwa [ht] at hm))
   fun v hv => (s3_cr _ _ _ fun i hi => (hv i hi).le).trans (congrArg Subtype.val (e.right_inv
     (by rw [ht]; exact hv))))).contDiffWithinAt
private lemma s3_ao {d : ℕ} (hd : 1 ≤ d) (e1 e2 : s3_C d) {z : s3_V d} (hz : z ≠ 0) {x : s3_S d} (h1
   : (e1 x).1 = s3_E z) (h0 : ∀ v ∈ s3_P d, s3_L v ≠ 0 → chartRep e1 e2 id v = s3_E (s3_I (s3_L
     v))) :
   ContDiffWithinAt ℝ s3_7 (chartRep e1 e2 id) (s3_H d) (e1 x).1 ∧
   s3_T e1 e2 id x = s3_F (s3_I z) * s3_K z * s3_G z ∧
   0 < (s3_T e1 e2 id x).det := by
 have hi := s3_am hd hz
 obtain ⟨hc, -, hm⟩ := conjugated_fderiv_eq (s3_em (inter_mem (s3_pn z) ((s3_cl (s3_ep
   z)).continuousAt.tendsto (isOpen_ne.mem_nhds (show s3_L _ ≠ 0
     by rwa [s3_2])))) fun v ⟨hv, hn⟩ => h0 v hv hn) hi.2.1
 have hj : s3_T e1 e2 id x = s3_F (s3_I z) * s3_K z * s3_G z := by
   dsimp only [s3_T, localJacobian]; rw [h1, hm, hi.2.2.fderiv, s3_ct, s3_tl]
 refine ⟨h1 ▸ hc, hj, ?_⟩
 rw [hj, det_mul, det_mul]; exact mul_pos (mul_pos (s3_ae hd _).2.2.1 hi.1) (s3_ae hd _).2.2.2
private lemma s3_ap {d : ℕ} (hd : 1 ≤ d) {x : s3_S d} (hx : x ∈ (s3_U d).source ∩ (s3_N d).source) :
   rawSouth x ≠ 0 ∧ ContDiffWithinAt ℝ s3_7 (chartRep (s3_U d) (s3_N d) id) (s3_H d) (s3_U d x).1 ∧
   s3_T (s3_U d) (s3_N d) id x = s3_F (s3_I (rawSouth x)) * s3_K (rawSouth x) * s3_G (rawSouth x) ∧
   0 < (s3_T (s3_U d) (s3_N d) id x).det :=
 have hu : rawSouth x ≠ 0 := fun h => hx.2 (by
   have := s3_sr hx.1; rw [h, southPt_zero] at this; simp [← this, southPole])
 ⟨hu, s3_ao hd _ _ hu rfl fun _ hv hn =>
   (s3_cr _ _ _ fun i hi => (hv i hi).le).trans (congrArg s3_E (s3_rp hd hn).2.2.2.1)⟩
private lemma s3_aq {d : ℕ} (hd : 1 ≤ d) {x : s3_S d} (hx : x ∈ (s3_N d).source ∩ (s3_U d).source) :
   rawNorth x ≠ 0 ∧ ContDiffWithinAt ℝ s3_7 (chartRep (s3_N d) (s3_U d) id) (s3_H d) (s3_N d x).1 ∧
   s3_T (s3_N d) (s3_U d) id x = s3_F (s3_I (rawNorth x)) * s3_K (rawNorth x) * s3_G (rawNorth x) ∧
   0 < (s3_T (s3_N d) (s3_U d) id x).det :=
 have hw : rawNorth x ≠ 0 := fun h => hx.2 (by
   have := s3_y hx.1; change s3_W _ = x at this; rw [h, s3_ac] at this; simp [← this, s3_3,
     northPole])
 ⟨hw, s3_ao hd _ _ hw rfl fun _ hv hn =>
   (s3_cr _ _ _ fun i hi => (hv i hi).le).trans (congrArg s3_E (s3_rp hd hn).2.2.2.2.1)⟩
private lemma s3_sphere_atlas_smooth_trans {d : ℕ} (hd : 1 ≤ d) (e1 : s3_C d) (h1 : e1 ∈ ({s3_U d,
   s3_N d} : Set _))
   (e2 : s3_C d)
   (h2 : e2 ∈ ({s3_U d, s3_N d} : Set _))
   (x : s3_S d) (hx : x ∈ e1.source ∩ e2.source) :
   ContDiffWithinAt ℝ s3_7 (chartRep e1 e2 id) (s3_H d) (e1 x).1 ∧ 0 < (s3_T e1 e2 id x).det := by
 rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
 · exact ⟨s3_an _ rfl hx.1, by simp [localJacobian_id_self _ hx.1]⟩
 · exact ⟨(s3_ap hd hx).2.1, (s3_ap hd hx).2.2.2⟩
 · exact ⟨(s3_aq hd hx).2.1, (s3_aq hd hx).2.2.2⟩
 · exact ⟨s3_an _ rfl hx.1, by simp [localJacobian_id_self _ hx.1]⟩
private noncomputable def shiftMetric {d : ℕ} (G : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (expShiftJacInv (logUnshift v)).transpose * G (logUnshift v) * expShiftJacInv (logUnshift v)
private noncomputable def mkSphereMetric {d : ℕ}
    (GS GN : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (e : OpenPartialHomeomorph (UnitSphere d) (HalfSpace d)) (v : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  @ite _ (e = stereoSouthChart d) (Classical.propDecidable _) (shiftMetric GS v) (shiftMetric GN v)
private noncomputable abbrev s3_5 {d : ℕ} := @shiftMetric d
private noncomputable def s3_mkSphereVol {d : ℕ}
    (GS : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) : MeasureTheory.Measure (UnitSphere d) :=
  (MeasureTheory.volume.withDensity fun u : Fin d → ℝ =>
    ENNReal.ofReal (Real.sqrt ((GS u).det))).map southPt
private lemma s3_ar {d : ℕ} (hd : 1 ≤ d) (G : s3_V d → s3_M d) {E : Set (s3_V d)} (hE :
   MeasurableSet E) :
   (∫⁻ v in s3_E '' E, s3_Q (√((s3_5 G v).det))) = ∫⁻ u in E, s3_Q (√((G u).det)) := by
 rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hE (fun u _
   => (s3_ah u).hasFDerivWithinAt)
   fun a _ b _ h => by rw [← s3_2 a, h, s3_2]]
 refine setLIntegral_congr_fun hE fun u _ => ?_
 have hj := s3_ae hd u
 rw [show (s3_4 (s3_F u)).det = exp (u ⟨0, hd⟩) from (det_toLin' _).trans hj.1, abs_of_pos (exp_pos
     _),
   show (s3_5 G (s3_E u)).det = exp (-u ⟨0, hd⟩) ^ 2 * (G u).det by
     simp only [shiftMetric, s3_2, det_mul, det_transpose, hj.2.1]; ring,
   sqrt_mul (sq_nonneg _), sqrt_sq (exp_pos _).le,
   ← ofReal_mul (exp_pos _).le, ← mul_assoc, ← exp_add, add_neg_cancel,
   exp_zero, one_mul]
private lemma s3_as {d : ℕ} (e : s3_C d) (raw : s3_S d → s3_V d) (pt : s3_V d → s3_S d) (he : ∀ x,
   (e x).1 = s3_E (raw x)) (h1 : ∀ u, raw (pt u) = u)
   (h0 : ∀ {x}, x ∈ e.source → pt (raw x) = x) {s : Set (s3_S d)} (hs : s ⊆ e.source) :
   (fun y => (e y).1) '' s = s3_E '' (pt ⁻¹' s) :=
 Set.ext fun _ => ⟨fun ⟨y, hy, h⟩ => ⟨raw y, by
     rw [Set.mem_preimage, h0 (hs hy)]; exact hy, (he y).symm.trans h⟩,
   fun ⟨u, hu, h⟩ => ⟨pt u, hu, (he _).trans ((congrArg _ (h1 _)).trans h)⟩⟩
private lemma s3_mkSphere_proofs {d : ℕ} (hd : 1 ≤ d) (GS GN : s3_V d → s3_M d) (h8 : ∀ u, (GS
   u).PosDef) (h9 : ∀ w, (GN w).PosDef)
   (ha : ∀ i j, ContDiff ℝ s3_7 (fun u => GS u i j))
   (hb : ∀ i j, ContDiff ℝ s3_7 (fun w => GN w i j))
   (hc : ∀ u : s3_V d, u ≠ 0 → GS u = (s3_K u)ᵀ * GN (s3_I u) * s3_K u) :
   let ch : Set (s3_C d) :=
     {s3_U d, s3_N d}
   (s3_U d ≠ s3_N d) ∧
   (∀ x : s3_S d, ∃ e ∈ ch, x ∈ e.source) ∧
   (∀ e ∈ ch, ∀ v ∈ e.target, (mkSphereMetric GS GN e v.1).PosDef) ∧
   (∀ e ∈ ch, ∀ i j : Fin d, ContDiffOn ℝ s3_7 (fun v
     => mkSphereMetric GS GN e v i j) (Subtype.val '' e.target)) ∧
   (∀ h0 ∈ ch, ∀ h3 ∈ ch, ∀ x ∈ h0.source ∩ h3.source, mkSphereMetric GS GN h0 (h0 x).1 = (s3_T h0
       h3 id x)ᵀ * mkSphereMetric GS GN h3 (h3 x).1 * s3_T h0 h3 id x) ∧
   (∀ e ∈ ch, ∀ s : Set (s3_S d), MeasurableSet s → s ⊆ e.source → s3_mkSphereVol GS s = ∫⁻ v in
     (fun y => (e y).1) '' s, s3_Q (√((mkSphereMetric GS GN e v).det))) := by
 intro ch; have ht := s3_al d
 have hy : ∀ (G : s3_V d → s3_M d), (∀ u, (G u).PosDef) → ∀ v, (s3_5 G v).PosDef := fun G hG _ =>
   (hG _).conjTranspose_mul_mul_same (s3_e (s3_ej _).1)
 have h7 : ∀ (G : s3_V d → s3_M d), (∀ i j, ContDiff ℝ s3_7 (fun u => G u i j)) → ∀ i j, ContDiffOn
     ℝ s3_7 (fun v => s3_5 G v i j) (s3_P d) :=
   fun G hG i j v hv => by
     have hq := s3_cl hv
     have ho : ∀ a b, ContDiffAt ℝ s3_7 (fun w => s3_G (s3_L w) a b) v := fun a b => by
         by_cases hl : a = b
         · subst hl; simp only [expShiftJacInv, diagonal_apply_eq]; split_ifs
           · exact contDiff_exp.contDiffAt.comp v (contDiffAt_pi.mp hq a).neg
           · exact contDiffAt_const
         · simp only [expShiftJacInv, diagonal_apply_ne _ hl]; exact contDiffAt_const
     simp only [shiftMetric, mul_apply, transpose_apply]
     exact (ContDiffAt.sum fun b _ => (ContDiffAt.sum fun a _ =>
       (ho a i).mul ((hG a b).contDiffAt.comp v hq)).mul (ho b j)).contDiffWithinAt
 have hr : ∀ (G1 G2 : s3_V d → s3_M d) (z : s3_V d), G1 z = (s3_K z)ᵀ * G2 (s3_I z) * s3_K z → s3_5
     G1 (s3_E z) = (s3_F (s3_I z) * s3_K z * s3_G z)ᵀ * s3_5 G2 (s3_E (s3_I z)) * (s3_F (s3_I z) *
         s3_K z * s3_G z) := fun G1 G2 z hn => by
   simp only [shiftMetric, s3_2, hn, transpose_mul]
   conv_lhs => rw [← (s3_ad (s3_I z) (G2 (s3_I z))).1]
   simp only [s3_ma]
 refine ⟨ht, fun x => if hx : x.1 0 = 1 then
     ⟨s3_N d, Or.inr rfl, show x.1 0 ≠ -1 by linarith⟩
     else ⟨s3_U d, Or.inl rfl, hx⟩,
   fun e he _ _ => by
     rcases he with rfl | rfl
     · simpa only [mkSphereMetric, ↓reduceIte] using hy GS h8 _
     · simpa only [mkSphereMetric, if_neg ht.symm] using hy GN h9 _,
   fun e he i j => by
     rcases he with rfl | rfl
     · simpa only [mkSphereMetric, ↓reduceIte] using (h7 GS ha i j).mono fun _ h
         => by obtain ⟨_, v, rfl⟩ := h; exact v
     · simpa only [mkSphereMetric, if_neg ht.symm] using (h7 GN hb i j).mono fun _ h
         => by obtain ⟨_, v, rfl⟩ := h; exact v,
   fun h0 h4 h3 h5 x hx => ?_, fun e he s hs h6 => ?_⟩
 · rcases h4 with rfl | rfl <;> rcases h5 with rfl | rfl
   · simp [localJacobian_id_self _ hx.1]
   · obtain ⟨hu, -, hj, -⟩ := s3_ap hd hx
     simp only [mkSphereMetric, ↓reduceIte, if_neg ht.symm, hj]
     change s3_5 GS (s3_E _) = _ * s3_5 GN (s3_E (rawNorth x)) * _
     rw [show rawNorth x = s3_I (rawSouth x) by
       conv_lhs => rw [← s3_sr hx.1]; exact (s3_rp hd hu).2.2.2.1]
     exact hr GS GN _ (hc _ hu)
   · obtain ⟨hw, -, hj, -⟩ := s3_aq hd hx; have hp := s3_rp hd hw
     have ho : s3_K (s3_I (rawNorth x)) * s3_K (rawNorth x) = 1 := by
       simp [s3_K, rawInvJac, hp.1, hp.2.2.2.2.2.2.2.2.1, (s3_np hw).ne']
     simp only [mkSphereMetric, ↓reduceIte, if_neg ht.symm, hj]
     change s3_5 GN (s3_E _) = _ * s3_5 GS (s3_E (rawSouth x)) * _
     rw [show rawSouth x = s3_I (rawNorth x) by
       conv_lhs => rw [← s3_y hx.1]; exact hp.2.2.2.2.1]
     exact hr GN GS _ (by rw [hc _ hp.2.1]; dsimp only [s3_I]; rw [hp.2.2.1, s3_n ho])
   · simp [localJacobian_id_self _ hx.1]
 · have hz : MeasurableSet (southPt ⁻¹' s) := hs.preimage (s3_v d).measurable
   rw [show s3_mkSphereVol GS s = ∫⁻ u in southPt ⁻¹' s, s3_Q (√((GS u).det))
     by simp [s3_mkSphereVol, Measure.map_apply (s3_v d).measurable hs,
       withDensity_apply _ hz]]
   rcases he with rfl | rfl
   · simp only [mkSphereMetric, ↓reduceIte, s3_as (s3_U d) rawSouth southPt (fun _ => rfl) (fun u
       => (s3_rs u).2) s3_sr h6,
       s3_ar hd GS hz]
   · have hk : MeasurableSet (s3_W ⁻¹' s) := hs.preimage (s3_w d).measurable
     simp only [mkSphereMetric, if_neg ht.symm, s3_as (s3_N d) rawNorth s3_W (fun _ => rfl) (fun w
       => (s3_rn w).2) s3_y h6,
       s3_ar hd GN hk]
     have m0 : (0 : s3_V d) ∉ southPt ⁻¹' s := fun h => h6 h
       (by rw [southPt_zero]; simp [southPole])
     have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
     have mp : s3_I '' (southPt ⁻¹' s) = s3_W ⁻¹' s \ {0} := Set.ext fun w =>
       ⟨by rintro ⟨u, hu, rfl⟩; have p := s3_rp hd fun h => m0 (h ▸ hu)
           exact ⟨by
             change s3_W (s3_I u) ∈ s; dsimp only [s3_W, s3_I]; rwa [p.2.2.2.2.2.1], p.2.1⟩,
        fun ⟨hw, w0⟩ => let p := s3_rp hd w0
           ⟨s3_I w, by
             change southPt (s3_I w) ∈ s
             rwa [← (s3_rp hd p.2.1).2.2.2.2.2.1, p.2.2.1], p.2.2.1⟩⟩
     rw [← setLIntegral_congr (sdiff_null_ae_eq_self (s := s3_W ⁻¹' s) (measure_singleton 0)), ←
       mp, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hz (fun _ hu
         => (s3_am hd fun h => m0 (h ▸ hu)).2.2.hasFDerivWithinAt)
         fun a h1 b h2 e => by
           dsimp only [s3_I] at e; rw [← (s3_rp hd fun h => m0 (h ▸ h1)).2.2.1, e,
           (s3_rp hd fun h => m0 (h ▸ h2)).2.2.1]]
     refine setLIntegral_congr_fun hz fun u hu => ?_
     have u0 : u ≠ 0 := fun h => m0 (h ▸ hu); have jd := (s3_am hd u0).1
     rw [show (s3_4 (s3_K u)).det = (s3_K u).det from det_toLin' _, abs_of_pos jd, hc u u0,
         det_mul, det_mul,
       det_transpose, mul_right_comm, ← sq, sqrt_mul (sq_nonneg _), sqrt_sq jd.le,
       show s3_Q _ = _ from ofReal_mul jd.le]
private noncomputable def roundRawMetric (d : ℕ) (u : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (4 / (1 + ∑ k : Fin d, u k ^ 2) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)
private lemma s3_at (d : ℕ) : ContDiff ℝ s3_7 (fun u : s3_V d => 4 / (1 + ∑ k, u k ^ 2) ^ 2) :=
 contDiff_const.div ((contDiff_const.add (ContDiff.sum fun k _
   => (contDiff_apply ℝ ℝ k).pow 2)).pow 2)
   fun u => (pow_pos (s3_g u) 2).ne'
private lemma s3_roundSphere_ok {d : ℕ} (hd : 2 ≤ d) : (∀ u, (roundRawMetric d u).PosDef) ∧ (∀ i j,
   ContDiff ℝ s3_7 (fun u => roundRawMetric d u i j)) ∧
   (∀ u : s3_V d, u ≠ 0 → roundRawMetric d u = (s3_K u)ᵀ * roundRawMetric d (s3_I u) * s3_K u) :=
     by
 refine ⟨fun u => PosDef.one.smul (div_pos (by norm_num) (pow_pos (s3_g u) 2)), fun i j => by
     simpa only [roundRawMetric, Matrix.smul_apply, smul_eq_mul] using (s3_at d).mul
       contDiff_const, fun u hu => ?_⟩
 have hp := s3_rp (by omega) hu; have hs := s3_np hu
 have h1 := (s3_g u).ne'; have h0 : 1 + (∑ k, u k ^ 2)⁻¹ ≠ 0 := by positivity
 simp only [roundRawMetric, rawInvJac, hp.1, transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
   smul_smul, Matrix.mul_one, hp.2.2.2.2.2.2.1]
 congr 1; have := hs.ne'; field_simp; ring
private noncomputable def roundSphere (d : ℕ) (hd : 2 ≤ d) :
    OrientedRiemannianStructure d (UnitSphere d) where
  charts := {stereoSouthChart d, stereoNorthChart d}
  cover := (s3_mkSphere_proofs (Nat.one_le_of_lt hd) _ _ (s3_roundSphere_ok hd).1
    (s3_roundSphere_ok hd).1 (s3_roundSphere_ok hd).2.1 (s3_roundSphere_ok hd).2.1
    (s3_roundSphere_ok hd).2.2).2.1
  smooth_transition := s3_sphere_atlas_smooth_trans (Nat.one_le_of_lt hd)
  metric := mkSphereMetric (roundRawMetric d) (roundRawMetric d)
  metric_posDef := (s3_mkSphere_proofs (Nat.one_le_of_lt hd) _ _ (s3_roundSphere_ok hd).1
    (s3_roundSphere_ok hd).1 (s3_roundSphere_ok hd).2.1 (s3_roundSphere_ok hd).2.1
    (s3_roundSphere_ok hd).2.2).2.2.1
  metric_smooth := (s3_mkSphere_proofs (Nat.one_le_of_lt hd) _ _ (s3_roundSphere_ok hd).1
    (s3_roundSphere_ok hd).1 (s3_roundSphere_ok hd).2.1 (s3_roundSphere_ok hd).2.1
    (s3_roundSphere_ok hd).2.2).2.2.2.1
  metric_compat := (s3_mkSphere_proofs (Nat.one_le_of_lt hd) _ _ (s3_roundSphere_ok hd).1
    (s3_roundSphere_ok hd).1 (s3_roundSphere_ok hd).2.1 (s3_roundSphere_ok hd).2.1
    (s3_roundSphere_ok hd).2.2).2.2.2.2.1
  vol := s3_mkSphereVol (roundRawMetric d)
  vol_chart := (s3_mkSphere_proofs (Nat.one_le_of_lt hd) _ _ (s3_roundSphere_ok hd).1
    (s3_roundSphere_ok hd).1 (s3_roundSphere_ok hd).2.1 (s3_roundSphere_ok hd).2.1
    (s3_roundSphere_ok hd).2.2).2.2.2.2.2
private noncomputable abbrev s3_R (d : ℕ) := roundSphere d
private noncomputable def s3_northBump (d : ℕ) (hd : 3 ≤ d) (w : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  @ite _ (d = 3) (Classical.propDecidable _)
    (Matrix.diagonal fun i : Fin d =>
      1 + @ite ℝ (i.1 = 0) (Classical.propDecidable _)
        ((1 / 6 : ℝ) * radialCutoff (∑ k : Fin d, w k ^ 2) *
          w ⟨1, Nat.lt_of_lt_of_le (Nat.one_lt_succ_succ 1) hd⟩ *
          w ⟨2, Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) hd⟩ ^ 2) 0)
    (weylObstructionMetric d w)
private noncomputable def southBump (d : ℕ) (u : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i : Fin d =>
    1 + @ite ℝ (i.1 = 0) (Classical.propDecidable _)
      (3 * radialCutoff (∑ k : Fin d, u k ^ 2)) 0
private noncomputable def deformedRawSouth (d : ℕ) (hd : 3 ≤ d) (u : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (4 / (1 + ∑ k : Fin d, u k ^ 2) ^ 2) •
    (@ite _ (∑ k : Fin d, u k ^ 2 ≤ 1) (Classical.propDecidable _)
      (southBump d u)
      ((rawInvOrth u).transpose * s3_northBump d hd (rawInvMap u) * rawInvOrth u))
private noncomputable def s3_deformedRawNorth (d : ℕ) (hd : 3 ≤ d) (w : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (4 / (1 + ∑ k : Fin d, w k ^ 2) ^ 2) •
    (@ite _ (∑ k : Fin d, w k ^ 2 ≤ 1) (Classical.propDecidable _)
      (s3_northBump d hd w)
      ((rawInvOrth w).transpose * southBump d (rawInvMap w) * rawInvOrth w))
private lemma s3_au (hd : 3 ≤ 3) : s3_northBump 3 hd = cottonObstructionMetric := by
 ext w i j; fin_cases i <;> fin_cases j <;> simp [s3_northBump, cottonObstructionMetric]
private lemma s3_deformedSphere_ok {d : ℕ} (hd : 3 ≤ d) : (∀ u, (deformedRawSouth d hd u).PosDef) ∧
   (∀ w, (s3_deformedRawNorth d hd w).PosDef) ∧
   (∀ i j, ContDiff ℝ s3_7 (fun u => deformedRawSouth d hd u i j)) ∧
   (∀ i j, ContDiff ℝ s3_7 (fun w => s3_deformedRawNorth d hd w i j)) ∧
   (∀ u : s3_V d, u ≠ 0 → deformedRawSouth d hd u = (s3_K u)ᵀ * s3_deformedRawNorth d hd (s3_I u) *
     s3_K u) := by
 have h0 : 1 ≤ d := by omega
 have h2 : (∀ w, (s3_northBump d hd w).PosDef) ∧ (∀ i j, ContDiff ℝ s3_7 (fun w
     => s3_northBump d hd w i j)) ∧
     (∀ w, 3 / 4 ≤ ∑ k, w k ^ 2 → s3_northBump d hd w = 1) := by
   by_cases h3 : d = 3
   · subst h3; have hc := cottonTensor_cottonObstructionMetric_zero; rw [s3_au hd]
     exact ⟨hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2⟩
   · have hw := weylTensor_weylObstructionMetric_zero (by omega : 4 ≤ d)
     rw [show s3_northBump d hd = weylObstructionMetric d by ext; simp [s3_northBump, h3]]
     exact ⟨hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2⟩
 have h4 : (∀ u, (southBump d u).PosDef) ∧ (∀ i j, ContDiff ℝ s3_7 (fun u => southBump d u i j)) ∧
     (∀ u, 3 / 4 ≤ ∑ k, u k ^ 2 → southBump d u = 1) :=
   ⟨fun u => PosDef.diagonal fun _ => by
       split_ifs <;> linarith [radialCutoff_nonneg (∑ k, u k ^ 2)],
    fun i j => by
       by_cases h1 : i = j
       · subst h1; simp only [southBump, diagonal_apply_eq]; split_ifs
         · exact contDiff_const.add (contDiff_const.mul (radialCutoff_contDiff.comp (s3_j d)))
         · exact contDiff_const
       · simp only [southBump, diagonal_apply_ne _ h1]; exact contDiff_const,
    fun u hu => by
      ext i j; by_cases h : i = j <;> simp [southBump, one_apply, h, radialCutoff_eq_zero hu]⟩
 have gl : ∀ (B1 B2 : s3_V d → s3_M d), (∀ u, (B1 u).PosDef) → (∀ w, (B2 w).PosDef) → (∀ i j,
     ContDiff ℝ s3_7 (fun u => B1 u i j)) →
     (∀ i j, ContDiff ℝ s3_7 (fun w => B2 w i j)) →
     (∀ u, 3 / 4 ≤ ∑ k, u k ^ 2 → B1 u = 1) → (∀ w, 3 / 4 ≤ ∑ k, w k ^ 2 → B2 w = 1) →
     let G := fun u : s3_V d => (4 / (1 + ∑ k, u k ^ 2) ^ 2) •
       (@ite _ (∑ k, u k ^ 2 ≤ 1) (s3_cp _) (B1 u) ((s3_B u)ᵀ * B2 (s3_I u) * s3_B u))
     (∀ u, (G u).PosDef) ∧ (∀ i j, ContDiff ℝ s3_7 (fun u => G u i j)) := by
   intro B1 B2 p1 p2 s1 s2 f1 f2 G
   have o1 : ∀ u : s3_V d, 3 / 4 < ∑ k, u k ^ 2 → ∑ k, u k ^ 2 < 4 / 3 → (s3_B u)ᵀ * B2 (s3_I u) *
       s3_B u = 1 := fun u hl hu => by
     have p := s3_rp h0 fun (h : u = 0) => by norm_num [h] at hl
     rw [f2 _ (p.1.symm ▸ (by norm_num : (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹) ▸ (inv_le_inv₀ (by norm_num)
       (by linarith)).mpr hu.le), Matrix.mul_one, p.2.2.2.2.2.2.1]
   refine ⟨fun u => PosDef.smul (by
       split_ifs with h; · exact p1 u
       exact (p2 _).conjTranspose_mul_mul_same (s3_e (s3_rp h0 fun z
         => h (by simp [z])).2.2.2.2.2.2.1))
       (div_pos (by norm_num) (pow_pos (s3_g u) 2)),
     fun i j => (s3_at d).mul (contDiff_iff_contDiffAt.mpr fun z => ?_)⟩
   by_cases hl : ∑ k, z k ^ 2 < 4 / 3
   · exact (s1 i j).contDiffAt.congr_of_eventuallyEq (s3_em ((s3_i _).mem_nhds hl) fun u (hu : _ <
       _) => by
         dsimp; split_ifs with h; · rfl
         rw [o1 u (by linarith) hu, f1 u (by linarith)])
   · have gt : 3 / 4 < ∑ k, z k ^ 2 := by linarith
     have z0 : z ≠ 0 := fun h => by norm_num [h] at gt
     have oc : ∀ a b, ContDiffAt ℝ s3_7 (fun u => s3_B u a b) z := fun a b =>
       contDiffAt_const.mul (contDiffAt_const.sub (((contDiffAt_const.mul (contDiff_apply ℝ ℝ
         a).contDiffAt).mul (contDiff_apply ℝ ℝ b).contDiffAt).div ((s3_j d).contDiffAt (x := z))
           (s3_np z0).ne'))
     refine (ContDiffAt.sum fun b (_ : b ∈ univ) => (ContDiffAt.sum fun a (_ : a ∈ univ) => (oc a
       i).mul
       ((s2 a b).contDiffAt.comp z (s3_am h0 z0).2.1)).mul (oc b j)).congr_of_eventuallyEq
       (s3_em ((isOpen_lt s3_cc (s3_h d)).mem_nhds gt) fun u (hu : 3 / 4 < ∑ k, u k ^ 2) => ?_)
     dsimp; change _ = ((s3_B u)ᵀ * B2 (s3_I u) * s3_B u) i j
     split_ifs with h; · rw [f1 u hu.le, o1 u hu (by linarith)]
     rfl
 obtain ⟨pS, sS⟩ := gl _ _ h4.1 h2.1 h4.2.1 h2.2.1 h4.2.2 h2.2.2
 obtain ⟨pN, sN⟩ := gl _ _ h2.1 h4.1 h2.2.1 h4.2.1 h2.2.2 h4.2.2
 refine ⟨pS, pN, sS, sN, fun u hu => ?_⟩
 have hp := s3_rp h0 hu; set s := ∑ k, u k ^ 2; have hs := s3_np hu
 simp only [deformedRawSouth, s3_deformedRawNorth, rawInvJac, hp.1, hp.2.2.1, transpose_smul,
   Matrix.mul_smul, Matrix.smul_mul, smul_smul]
 rw [show s⁻¹ * (4 / (1 + s⁻¹) ^ 2 * s⁻¹) = 4 / (1 + s) ^ 2 by
   have : 0 < s := hs; field_simp; ring]
 congr 1; rcases lt_trichotomy s 1 with hlt | heq | hgt
 · rw [if_pos hlt.le, if_neg (not_le.mpr (one_lt_inv_iff₀.mpr ⟨hs, hlt⟩)), s3_n
     hp.2.2.2.2.2.2.2.2.1]
 · rw [if_pos heq.le, if_pos (by simp [heq]), h4.2.2 u (by change 3 / 4 ≤ s; linarith), h2.2.2 _
     (by rw [hp.1, heq]; norm_num), Matrix.mul_one, hp.2.2.2.2.2.2.1]
 · rw [if_neg (not_le.mpr hgt), if_pos (inv_le_one_of_one_le₀ hgt.le)]
private noncomputable def deformedSphere (d : ℕ) (hd : 3 ≤ d) :
    OrientedRiemannianStructure d (UnitSphere d) where
  charts := {stereoSouthChart d, stereoNorthChart d}
  cover := (s3_mkSphere_proofs (Nat.one_le_of_lt (Nat.lt_of_succ_le hd)) _ _
    (s3_deformedSphere_ok hd).1 (s3_deformedSphere_ok hd).2.1 (s3_deformedSphere_ok hd).2.2.1
    (s3_deformedSphere_ok hd).2.2.2.1 (s3_deformedSphere_ok hd).2.2.2.2).2.1
  smooth_transition := s3_sphere_atlas_smooth_trans (Nat.one_le_of_lt (Nat.lt_of_succ_le hd))
  metric := mkSphereMetric (deformedRawSouth d hd) (s3_deformedRawNorth d hd)
  metric_posDef := (s3_mkSphere_proofs (Nat.one_le_of_lt (Nat.lt_of_succ_le hd)) _ _
    (s3_deformedSphere_ok hd).1 (s3_deformedSphere_ok hd).2.1 (s3_deformedSphere_ok hd).2.2.1
    (s3_deformedSphere_ok hd).2.2.2.1 (s3_deformedSphere_ok hd).2.2.2.2).2.2.1
  metric_smooth := (s3_mkSphere_proofs (Nat.one_le_of_lt (Nat.lt_of_succ_le hd)) _ _
    (s3_deformedSphere_ok hd).1 (s3_deformedSphere_ok hd).2.1 (s3_deformedSphere_ok hd).2.2.1
    (s3_deformedSphere_ok hd).2.2.2.1 (s3_deformedSphere_ok hd).2.2.2.2).2.2.2.1
  metric_compat := (s3_mkSphere_proofs (Nat.one_le_of_lt (Nat.lt_of_succ_le hd)) _ _
    (s3_deformedSphere_ok hd).1 (s3_deformedSphere_ok hd).2.1 (s3_deformedSphere_ok hd).2.2.1
    (s3_deformedSphere_ok hd).2.2.2.1 (s3_deformedSphere_ok hd).2.2.2.2).2.2.2.2.1
  vol := s3_mkSphereVol (deformedRawSouth d hd)
  vol_chart := (s3_mkSphere_proofs (Nat.one_le_of_lt (Nat.lt_of_succ_le hd)) _ _
    (s3_deformedSphere_ok hd).1 (s3_deformedSphere_ok hd).2.1 (s3_deformedSphere_ok hd).2.2.1
    (s3_deformedSphere_ok hd).2.2.2.1 (s3_deformedSphere_ok hd).2.2.2.2).2.2.2.2.2
private lemma s3_av {d : ℕ} {μ : ℝ} (h0 : 0 < μ) (x : s3_S d) : 0 < (1 - x.1 0) + μ ^ 2 * (1 + x.1
   0) := by
 have := abs_le.mp (s3_s x 0); have := sq_pos_of_pos h0
 by_cases h : x.1 0 ≤ 0 <;> nlinarith
private lemma s3_aw {d : ℕ} {lam : ℝ} (h0 : 0 < lam) (x : s3_S d) :
   let D := (1 - x.1 0) + lam ^ 2 * (1 + x.1 0)
   ∑ i : Fin (d + 1), (Fin.cases ((lam ^ 2 * (1 + x.1 0) - (1 - x.1 0)) / D) (fun j : Fin d
       => 2 * lam * x.1 j.succ / D) i : ℝ) ^ 2 = 1 := by
 intro D; have hD : D ≠ 0 := (s3_av h0 x).ne'
 rw [Fin.sum_univ_succ]; simp only [cases_zero, cases_succ, div_pow, mul_pow]
 rw [← Finset.sum_div, ← mul_sum, s3_t]; field_simp; dsimp [D]; ring
end

/-- Conformal Mobius dilation `ψ_λ : S^d → S^d` fixing `southPole d` and `northPole d`, represented
in `stereoSouthChart d` by `u ↦ λ u` and in `stereoNorthChart d` by `w ↦ λ⁻¹ w` (for `λ > 0`, and
equal to the identity for `λ ≤ 0`). -/
noncomputable def mobiusDilation (d : ℕ) (lam : ℝ) (x : UnitSphere d) : UnitSphere d :=
  @dite _ (0 < lam ∧ ∃ y : UnitSphere d, y.1 = Fin.cases
      ((lam ^ 2 * (1 + x.1 0) - (1 - x.1 0)) / ((1 - x.1 0) + lam ^ 2 * (1 + x.1 0)))
      (fun j : Fin d => 2 * lam * x.1 j.succ / ((1 - x.1 0) + lam ^ 2 * (1 + x.1 0))))
    (Classical.propDecidable _) (fun h => Classical.choose h.2) (fun _ => x)

section
open MeasureTheory Filter Finset Matrix Real ENNReal Metric Function
open LinearMap (toMatrix' toMatrix'_comp toMatrix'_mulVec det_id)
open Set (disjoint_left nonempty_Icc not_nonempty_iff_eq_empty mem_singleton_iff)
open ContinuousLinearMap (proj_apply coe_coe apply)
open Filter.Eventually (of_forall)
open Fin (cases_zero cases_succ succ_ne_zero)
open scoped Matrix
private noncomputable abbrev s3_D (d : ℕ) := mobiusDilation d
private lemma s3_ax {d : ℕ} {lam : ℝ} (h0 : 0 < lam) (x : s3_S d) : (s3_D d lam x).1 = Fin.cases
     ((lam ^ 2 * (1 + x.1 0) - (1 - x.1 0)) / ((1 - x.1 0) + lam ^ 2 * (1 + x.1 0)))
     (fun j : Fin d => 2 * lam * x.1 j.succ / ((1 - x.1 0) + lam ^ 2 * (1 + x.1 0))) := by
 have h1 : 0 < lam ∧ ∃ y : s3_S d, y.1 = Fin.cases ((lam ^ 2 * (1 + x.1 0) - (1 - x.1 0)) / ((1 -
     x.1 0) + lam ^ 2 * (1 + x.1 0)))
     (fun j : Fin d => 2 * lam * x.1 j.succ / ((1 - x.1 0) + lam ^ 2 * (1 + x.1 0))) :=
   ⟨h0, ⟨_, s3_aw h0 x⟩, rfl⟩
 unfold s3_D mobiusDilation; rw [dif_pos h1]; exact Classical.choose_spec h1.2
private lemma mobiusDilation_charts {d : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    Continuous (mobiusDilation d lam) ∧
    (∀ lam₂ : ℝ, 0 < lam₂ → ∀ x : UnitSphere d,
      mobiusDilation d lam (mobiusDilation d lam₂ x) = mobiusDilation d (lam * lam₂) x) ∧
    mobiusDilation d 1 = id ∧
    mobiusDilation d lam (southPole d) = southPole d ∧
    mobiusDilation d lam (northPole d) = northPole d ∧
    (∀ u : Fin d → ℝ, mobiusDilation d lam (southPt u) = southPt (lam • u)) ∧
    (∀ w : Fin d → ℝ, mobiusDilation d lam (s3_northPt w) = s3_northPt (lam⁻¹ • w)) ∧
    (∀ x : UnitSphere d, (mobiusDilation d lam x).1 0 = 1 ↔ x.1 0 = 1) ∧
    (∀ x : UnitSphere d, (mobiusDilation d lam x).1 0 = -1 ↔ x.1 0 = -1) := by
 have h0 : Continuous (s3_D d lam) := by
   rw [show s3_D d lam = fun x => ⟨_, s3_aw hlam x⟩ from funext fun x
     => Subtype.ext (s3_ax hlam x)]
   have cd : Continuous fun x : s3_S d => 1 - x.1 0 + lam ^ 2 * (1 + x.1 0) := (s3_cc.sub (s3_x
     0)).add (s3_cc.mul (s3_cc.add (s3_x 0)))
   exact Continuous.subtype_mk (continuous_pi fun i => Fin.cases (((s3_cc.mul (s3_cc.add (s3_x
     0))).sub (s3_cc.sub (s3_x 0))).div cd fun x => (s3_av hlam x).ne')
     (fun j => (s3_cc.mul (s3_x j.succ)).div cd fun x => (s3_av hlam x).ne') i) _
 have h1 : ∀ μ : ℝ, 0 < μ → ∀ x : s3_S d, s3_D d lam (s3_D d μ x) = s3_D d (lam * μ) x := fun μ h8
     x => by
   have := (s3_av h8 x).ne'; have h4 := (s3_av (mul_pos hlam h8) x).ne'
   have h3 := (s3_av hlam (s3_D d μ x)).ne'
   apply Subtype.ext; rw [s3_ax hlam, s3_ax (mul_pos hlam h8)]; rw [s3_ax h8] at h3 ⊢
   exact funext fun i => Fin.cases (by dsimp at h3 ⊢; rw [div_eq_div_iff h3 h4]; field_simp; ring)
     (fun _ => by dsimp at h3 ⊢; rw [div_eq_div_iff h3 h4]; field_simp; ring) i
 have hS : ∀ u : s3_V d, s3_D d lam (southPt u) = southPt (lam • u) := fun u => by
   set s := ∑ k, u k ^ 2
   have h6 : ∑ k, (lam • u) k ^ 2 = lam ^ 2 * s := by simp [Pi.smul_apply, mul_pow, ← mul_sum, s]
   have : 1 + s ≠ 0 := (s3_g u).ne'; have h2 : 1 + lam ^ 2 * s ≠ 0 := (h6 ▸ s3_g (lam • u)).ne'
   have hD : 1 - (s - 1) / (1 + s) + lam ^ 2 * (1 + (s - 1) / (1 + s)) ≠ 0 := (s3_av hlam (southPt
     u)).ne'
   refine Subtype.ext ((s3_ax hlam _).trans (funext fun i => Fin.cases ?_ (fun j => ?_) i))
   · simp only [southPt, cases_zero, h6]; rw [div_eq_div_iff hD h2]; field_simp; ring
   · simp only [southPt, cases_zero, cases_succ, h6]; rw [div_eq_div_iff hD h2]
     simp only [Pi.smul_apply, smul_eq_mul]; field_simp [s]; ring
 have h7 : s3_D d lam (s3_3 d) = s3_3 d := Subtype.ext ((s3_ax hlam _).trans (funext fun i
   => Fin.cases
     (by simp only [cases_zero, northPole, ↓reduceIte]; have := hlam.ne'; field_simp; ring)
     (fun _ => by simp [northPole, succ_ne_zero]) i))
 have hN : ∀ w : s3_V d, s3_D d lam (s3_W w) = s3_W (lam⁻¹ • w) := fun w => by
   by_cases hw : w = 0; · simpa [hw, s3_ac] using h7
   have h5 : 1 ≤ d := Nat.pos_of_ne_zero fun h => by subst h; exact hw (Subsingleton.elim _ _)
   have hp := s3_rp h5 hw; have := hlam.ne'; have := (s3_np hp.2.1).ne'
   rw [show s3_W w = southPt (s3_I w) by rw [← (s3_rp h5 hp.2.1).2.2.2.2.2.1, hp.2.2.1], hS,
     ← (s3_rp h5 (smul_ne_zero hlam.ne' hp.2.1)).2.2.2.2.2.1]
   refine congrArg s3_W (funext fun i => ?_)
   have fn : ∀ u : s3_V d, ∑ k, u k ^ 2 ≠ 0 → s3_I (lam • u) i = (lam⁻¹ • s3_I u) i := fun u hu
       => by
     simp only [s3_I, rawInvMap, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]; field_simp
   exact (fn _ this).trans (by dsimp only [s3_I]; rw [hp.2.2.1])
 refine ⟨h0, h1, funext fun x => Subtype.ext ((s3_ax one_pos x).trans (funext fun i
     => Fin.cases (by simp only [cases_zero, id_eq]; ring) (fun _
       => by simp only [cases_succ, id_eq]; ring) i)),
   show s3_D d lam _ = _ by rw [← southPt_zero, hS, smul_zero],
   h7, hS, hN,
   fun x => by rw [s3_ax hlam]; simp only [cases_zero,
                 div_eq_one_iff_eq (s3_av hlam x).ne']
               exact ⟨fun h => by linarith, fun h => by rw [h]; ring⟩,
   fun x => by rw [s3_ax hlam]; simp only [cases_zero,
                 div_eq_iff (s3_av hlam x).ne']
               have := sq_pos_of_pos hlam; exact ⟨fun h => by nlinarith, fun h => by rw [h]; ring⟩⟩
private alias s3_mc := mobiusDilation_charts
private lemma s3_ay {d : ℕ} {gM : s3_O d} (h0 : s3_A d gM) : IsClosedManifold gM := fun e he x hx i
   hi => by
 rw [h0] at he; rcases he with rfl | rfl <;> exact (s3_9 _ hx) i hi
private lemma rawMetric_props {d : ℕ} (_hd : 1 ≤ d)
    (gM : OrientedRiemannianStructure d (UnitSphere d)) (hatlas : s3_hasStereo d gM)
    (e : OpenPartialHomeomorph (UnitSphere d) (HalfSpace d)) (he : e ∈ gM.charts) :
    let G := fun u : Fin d → ℝ =>
      (expShiftJac u).transpose * gM.metric e (expShift u) * expShiftJac u
    (∀ u : Fin d → ℝ, (G u).PosDef) ∧
    (∀ i j : Fin d, ContDiff ℝ (⊤ : ℕ∞) (fun u => G u i j)) ∧
    (∀ u : Fin d → ℝ, gM.metric e (expShift u) = shiftMetric G (expShift u)) ∧
    G 0 = gM.metric e (expShift 0) := by
 intro G
 have h0 : Subtype.val '' e.target = s3_P d := by
   rw [hatlas] at he; rcases he with rfl | rfl <;> exact Set.ext fun v =>
     ⟨fun ⟨_, hw, h⟩ => h ▸ hw, fun hv => ⟨⟨v, fun i hi => (hv i hi).le⟩, hv, rfl⟩⟩
 have h2 : ∀ a b : Fin d, ContDiff ℝ s3_7 (fun u => s3_F u a b) := fun a b => by
   by_cases h : a = b
   · subst h; simp only [expShiftJac, diagonal_apply_eq]; split_ifs <;> fun_prop
   · simp only [expShiftJac, diagonal_apply_ne _ h]; exact contDiff_const
 have h1 : ∀ a b, ContDiff ℝ s3_7 (fun u => gM.metric e (s3_E u) a b) := fun a b =>
   contDiff_iff_contDiffAt.mpr fun u => ((gM.metric_smooth e he a b).contDiffAt ((show IsOpen
     (Subtype.val '' e.target) by rw [h0]; exact isOpen_posHalfSpace d).mem_nhds
       (h0.symm ▸ s3_ep u))).comp u (s3_af d).contDiffAt
 refine ⟨fun u => (gM.metric_posDef e he ⟨s3_E u, s3_expShift_mem_half u⟩
     (by rw [hatlas] at he; rcases he with rfl | rfl <;> exact s3_ep u)
     ).conjTranspose_mul_mul_same (s3_e (s3_ej u).2),
   fun i j => by simp only [G, mul_apply, transpose_apply]
                 exact ContDiff.sum fun b _ => (ContDiff.sum fun a _ =>
                   (h2 a i).mul (h1 a b)).mul (h2 b j),
   fun u => (s3_ad u _).2.symm.trans (by simp [shiftMetric, s3_2, G]),
   by
     change (s3_F 0)ᵀ * _ * s3_F 0 = _
     rw [show s3_F (0 : s3_V d) = 1 by
        ext a b; by_cases h : a = b
        · subst h; simp [expShiftJac]
        · simp [expShiftJac, h]]; simp⟩
private lemma s3_az {d : ℕ} (hd : 1 ≤ d) (gM : s3_O d) (h0 : s3_A d gM) : gM.vol = s3_mkSphereVol
   (fun u : s3_V d =>
     (s3_F u)ᵀ * gM.metric (s3_U d) (s3_E u) * s3_F u) := by
 have h4 : s3_U d ∈ gM.charts := by rw [h0]; exact Or.inl rfl
 have h1 := rawMetric_props hd gM h0 _ h4
 have h2 : gM.vol {s3_3 d} = 0 := by
   rw [gM.vol_chart _ (by rw [h0]; exact Or.inr rfl) _ (measurableSet_singleton _) fun x hx =>
     by rw [mem_singleton_iff.mp hx]; exact show (s3_3 d).1 0 ≠ -1 by
          simp only [northPole, ↓reduceIte]; norm_num]
   have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩; simp [measure_singleton]
 ext s hs
 have sb : s \ {s3_3 d} ⊆ (s3_U d).source := fun x h e =>
   h.2 ((s3_un x).mpr e)
 have pm : MeasurableSet (southPt ⁻¹' s) := hs.preimage (s3_v d).measurable
 have im : MeasurableSet (s3_E '' (southPt ⁻¹' s)) := by
   rw [show s3_E '' (southPt ⁻¹' s) = s3_P d ∩ s3_L ⁻¹' (southPt ⁻¹' s) from Set.ext fun w
     => ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨s3_ep u,
         by rwa [Set.mem_preimage, s3_2]⟩,
       fun ⟨hw, hl⟩ => ⟨s3_L w, hl, s3_ab hw⟩⟩]
   exact (isOpen_posHalfSpace d).measurableSet.inter (pm.preimage (measurable_pi_iff.mpr fun i =>
     by simp only [logUnshift]; split_ifs
        · exact measurable_log.comp (measurable_pi_apply i)
        · exact measurable_pi_apply i))
 rw [(measure_sdiff_null (s := s) h2).symm, gM.vol_chart _ h4 _ (hs.diff (measurableSet_singleton
   _)) sb,
   (s3_as (s3_U d) rawSouth southPt (fun _ => rfl) (fun u => (s3_rs u).2) s3_sr sb).trans (congrArg
     _ (Set.ext fun u => ⟨fun h => h.1, fun h => ⟨h,
       fun n => (s3_rs u).1 (by rw [mem_singleton_iff.mp n]; simp [northPole])⟩⟩))]
 change (∫⁻ u in s3_E '' (southPt ⁻¹' s), _) = _
 refine (setLIntegral_congr_fun im fun _ ⟨u, _, h⟩ => ?_).trans ((s3_ar hd (fun u
   => (s3_F u)ᵀ * gM.metric (s3_U d) (s3_E u) * s3_F u) pm).trans ?_)
 · rw [← h]; exact congrArg (fun M => s3_Q (√M.det)) (h1.2.2.1 u)
 · simp [s3_mkSphereVol, Measure.map_apply (s3_v d).measurable hs, withDensity_apply _ pm]
private lemma sphere_integral_eq_rawSouth {d : ℕ} (hd : 1 ≤ d)
    (gM : OrientedRiemannianStructure d (UnitSphere d)) (hatlas : s3_hasStereo d gM)
    {φ : UnitSphere d → ℝ} (hφ : MeasureTheory.AEStronglyMeasurable φ gM.vol) :
    let GS := fun u : Fin d → ℝ =>
      (expShiftJac u).transpose * gM.metric (stereoSouthChart d) (expShift u) * expShiftJac u
    (∫ x : UnitSphere d, φ x ∂gM.vol) =
      ∫ u : Fin d → ℝ, φ (southPt u) * Real.sqrt ((GS u).det) := by
 intro GS; have h0 := rawMetric_props hd gM hatlas _ (by rw [hatlas]; exact Or.inl rfl)
 have h2 : gM.vol = s3_mkSphereVol GS := s3_az hd gM hatlas
 have h1 : Continuous (fun u => √((GS u).det)) := continuous_sqrt.comp (Continuous.matrix_det
   (s3_cm fun i j => (h0.2.1 i j).continuous))
 change (∫ x, φ x ∂gM.vol) = _; rw [h2] at hφ ⊢; unfold s3_mkSphereVol at hφ ⊢
 rw [integral_map (s3_v d).aemeasurable hφ, integral_withDensity_eq_integral_toReal_smul
   h1.measurable.ennreal_ofReal (of_forall fun _ => ofReal_lt_top)]
 exact integral_congr_ae (of_forall fun u => by
   dsimp only; rw [toReal_ofReal (sqrt_nonneg _), smul_eq_mul, mul_comm])
private noncomputable abbrev s3_ba {d : ℕ} (g : s3_O d) (e : s3_C d) (u : s3_V d) : s3_M d := (s3_F
 u)ᵀ * g.metric e (s3_E u) * s3_F u
private def s3_bb {d : ℕ} (gM gN : s3_O d) (f : s3_S d → s3_S d) (FS FN : s3_V d → s3_V d) : Prop :=
 IsOrientationPreservingImmersion gM gN f ∧
 (∀ u, s3_Y gM gN f (southPt u) = s3_1 (s3_ba gM (s3_U d) u) (s3_ba gN (s3_U d) (FS u)) (s3_8 FS
     u)) ∧
 (∀ w, s3_Y gM gN f (s3_W w) = s3_1 (s3_ba gM (s3_N d) w) (s3_ba gN (s3_N d) (FN w)) (s3_8 FN w))
private lemma s3_bc {d : ℕ} (hd : 1 ≤ d) {gM gN : s3_O d} (hM : s3_A d gM) (hN : s3_A d gN) {f :
   s3_S d → s3_S d} (ht : Continuous f) {FS FN : s3_V d → s3_V d}
   (he : ∀ u, f (southPt u) = southPt (FS u)) (hb : ∀ w, f (s3_W w) = s3_W (FN w))
   (h9 : ContDiff ℝ s3_7 FS) (h8 : ContDiff ℝ s3_7 FN)
   (ho : ∀ u, 0 < (s3_8 FS u).det)
   (hl : ∀ w, 0 < (s3_8 FN w).det) :
   s3_bb gM gN f FS FN := by
 have hu : ∀ {h3 h4 : s3_C d} {x G} {z : s3_V d}, chartRep h3 h4 f =ᶠ[nhds (s3_E z)] (fun v
     => s3_E (G (s3_L v))) →
     (h3 x).1 = s3_E z → ContDiffAt ℝ s3_7 G z →
     0 < (s3_8 G z).det →
     ContDiffWithinAt ℝ s3_7 (chartRep h3 h4 f) (s3_H d) (h3 x).1 ∧
       0 < (s3_T h3 h4 f x).det := fun hs q2 hG hk => by
   obtain ⟨hg, -, hm⟩ := conjugated_fderiv_eq hs hG; refine ⟨q2 ▸ hg, ?_⟩
   dsimp only [s3_T, localJacobian]; rw [q2, hm, det_mul, det_mul]
   exact mul_pos (mul_pos (s3_ae hd _).2.2.1 hk) (s3_ae hd _).2.2.2
 have hh : ∀ {h3 h4 : s3_C d} {x F} {z : s3_V d}, ContDiff ℝ s3_7 F → (∀ u, 0 < (s3_8 F u).det) →
     F z ≠ 0 → (h3 x).1 = s3_E z →
     (∀ v ∈ s3_P d, F (s3_L v) ≠ 0 → chartRep h3 h4 f v = s3_E (s3_I (F (s3_L v)))) →
     ContDiffWithinAt ℝ s3_7 (chartRep h3 h4 f) (s3_H d) (h3 x).1 ∧
       0 < (s3_T h3 h4 f x).det := fun {_ _ _ F z} ha hFd hFz q2 hz => by
   have hi := s3_am hd hFz
   refine hu (G := s3_I ∘ F) (s3_em (inter_mem (s3_pn z) ((ha.continuous.continuousAt.comp (s3_cl
     (s3_ep z)).continuousAt).tendsto (isOpen_ne.mem_nhds
       (by change F (s3_L (s3_E z)) ≠ 0; rwa [s3_2]))))
     fun v ⟨hv, hn⟩ => hz v hv hn) q2 (hi.2.1.comp z ha.contDiffAt) ?_
   dsimp only [s3_8, s3_I]; rw [((hi.2.2 : HasFDerivAt s3_I _ _).comp z (ha.differentiable (by
     simp) z).hasFDerivAt).fderiv]
   change 0 < (toMatrix' (LinearMap.comp _ _)).det
   rw [toMatrix'_comp, s3_ct, s3_tl, det_mul]; exact mul_pos hi.1 (hFd z)
 have hy : ∀ v ∈ s3_P d, chartRep (s3_U d) (s3_U d) f v = s3_E (FS (s3_L v)) := fun v hv => by
   rw [s3_cr _ _ _ fun i hi => (hv i hi).le]
   change s3_E (rawSouth (f (southPt _))) = _; rw [he, (s3_rs _).2]
 have hx : ∀ v ∈ s3_P d, chartRep (s3_N d) (s3_N d) f v = s3_E (FN (s3_L v)) := fun v hv => by
   rw [s3_cr _ _ _ fun i hi => (hv i hi).le]
   change s3_E (rawNorth (f (s3_W _))) = _; rw [hb, (s3_rn _).2]
 have hj : ∀ x h3, h3 ∈ gM.charts → x ∈ h3.source → ∀ h4, h4 ∈ gN.charts → f x ∈ h4.source →
     ContDiffWithinAt ℝ s3_7 (chartRep h3 h4 f) (s3_H d) (h3 x).1 ∧
       0 < (s3_T h3 h4 f x).det := fun x h3 h5 h1 h4 h6 h2 => by
   rw [hM] at h5; rw [hN] at h6; rcases h5 with rfl | rfl <;> rcases h6 with rfl | rfl
   · exact hu (s3_em (s3_pn _) hy) rfl h9.contDiffAt (ho _)
   · exact hh h9 ho (fun h0 => h2 (by
       rw [← s3_sr h1, he, h0, southPt_zero]; simp [southPole])) rfl fun v hv hn => by
       rw [s3_cr _ _ _ fun i hi => (hv i hi).le]
       change s3_E (rawNorth (f (southPt _))) = _; rw [he, (s3_rp hd hn).2.2.2.1]
   · exact hh h8 hl (fun h0 => h2 (by
       rw [← s3_y h1, hb, h0, s3_ac]; simp [northPole])) rfl fun v hv hn => by
       rw [s3_cr _ _ _ fun i hi => (hv i hi).le]
       change s3_E (rawSouth (f (s3_W _))) = _; rw [hb, (s3_rp hd hn).2.2.2.2.1]
   · exact hu (s3_em (s3_pn _) hx) rfl h8.contDiffAt (hl _)
 have h7 : IsOrientationPreservingImmersion gM gN f := ⟨⟨ht, fun x h3 h5 h1 h4 h6 h2
   => let ⟨hc, hdt⟩ := hj x h3 h5 h1 h4 h6 h2
     ⟨hc, fun a b hf => s3_e ((s3_T h3 h4 f x).nonsing_inv_mul (isUnit_iff_ne_zero.mpr hdt.ne'))
       (by
         simpa only [s3_T, localJacobian, ← toLin'_apply, toLin'_toMatrix', coe_coe] using hf)⟩⟩,
    fun x h3 h5 h1 h4 h6 h2 => (hj x h3 h5 h1 h4 h6 h2).2⟩
 have hp : ∀ (e : s3_C d), e ∈ gM.charts → e ∈ gN.charts → ∀ (pt : s3_V d → s3_S d) F, ContDiff ℝ
     s3_7 F →
     (∀ z, pt z ∈ e.source) → (∀ z, (e (pt z)).1 = s3_E z) → (∀ z, f (pt z) = pt (F z)) →
     (∀ v ∈ s3_P d, chartRep e e f v = s3_E (F (s3_L v))) → ∀ z,
     s3_Y gM gN f (pt z) = s3_1 (s3_ba gM e z) (s3_ba gN e (F z)) (s3_8 F z) :=
   fun e hq hr pt F ha q0 heq hw hz z => by
     have q1 : f (pt z) ∈ e.source := hw z ▸ q0 (F z)
     dsimp only [s3_Y]; rw [pointwiseDistortion_eq_chart gM gN ht.continuousAt hq (q0 z) hr q1
         ((h7.1.2 _ _ hq (q0 z) _ hr q1).1.differentiableWithinAt (by simp)),
       heq z, hw z, heq (F z), ← distToCO_chart_invariant (s3_ae hd z).2.2.1 (s3_ae hd (F z)).2.2.1
         _,
       show localJacobian e e f (pt z) = s3_F (F z) * _ * s3_G z by
         dsimp only [s3_T, localJacobian]; rw [heq z]; exact (conjugated_fderiv_eq (s3_em (s3_pn z)
           hz) ha.contDiffAt).2.2,
       inv_eq_left_inv (s3_ej (F z)).2]
     simp only [← s3_ma, (s3_ej _).2, Matrix.one_mul]
     rw [s3_ma _ (s3_G z), show s3_G z * s3_F z = 1 from (s3_ej z).2, Matrix.mul_one]
 exact ⟨h7, hp _ (by rw [hM]; exact Or.inl rfl) (by rw [hN]; exact Or.inl rfl) southPt FS h9 (fun z
     => (s3_rs z).1) (fun z => congrArg s3_E (s3_rs z).2) he hy,
   hp _ (by rw [hM]; exact Or.inr rfl) (by rw [hN]; exact Or.inr rfl) s3_W FN h8 (fun z
     => (s3_rn z).1) (fun z => congrArg s3_E (s3_rn z).2) hb hx⟩
private lemma s3_bd {d : ℕ} (hd : 1 ≤ d) {g₁ g₂ : s3_O d} (h1 : s3_A d g₁) (h2 : s3_A d g₂) {μ : ℝ}
   (h3 : 0 < μ) :
   s3_bb g₁ g₂ (s3_D d μ) (fun v => μ • v) (fun v => μ⁻¹ • v) :=
 have mc := s3_mc (d := d) h3
 have h0 : ∀ {a : ℝ}, 0 < a → ∀ u : s3_V d, 0 < (s3_8 (fun v : s3_V d => a • v) u).det := fun ha u
   => by simp [s3_q, pow_pos ha d]
 s3_bc hd h1 h2 mc.1 mc.2.2.2.2.2.1 mc.2.2.2.2.2.2.1 (contDiff_id.const_smul μ)
   (contDiff_id.const_smul μ⁻¹) (h0 h3) (h0 (inv_pos.mpr h3))
private lemma mobiusDilation_diffeo_any {d : ℕ} (hd : 1 ≤ d)
    {gM gN : OrientedRiemannianStructure d (UnitSphere d)}
    (hM : s3_hasStereo d gM) (hN : s3_hasStereo d gN)
    {lam : ℝ} (hlam : 0 < lam) :
    IsSmoothOrientedDiffeo gM gN (mobiusDilation d lam) ∧
    (∀ u : Fin d → ℝ,
      let GS := (expShiftJac u).transpose *
        gM.metric (stereoSouthChart d) (expShift u) * expShiftJac u
      let HN := (expShiftJac (lam • u)).transpose *
        gN.metric (stereoSouthChart d) (expShift (lam • u)) * expShiftJac (lam • u)
      pointwiseDistortion gM gN (mobiusDilation d lam) (southPt u) =
        distToCO GS HN (lam • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
 have mc := s3_mc (d := d) hlam; have mci := s3_mc (d := d) (inv_pos.mpr hlam)
 have h0 := s3_bd hd hM hN hlam
 exact ⟨⟨s3_D d lam⁻¹, fun x
   => (mci.2.1 lam hlam x).trans (by rw [inv_mul_cancel₀ hlam.ne', mc.2.2.1]; rfl),
   fun y => (mc.2.1 lam⁻¹ (inv_pos.mpr hlam) y).trans
     (by rw [mul_inv_cancel₀ hlam.ne', mc.2.2.1]; rfl),
   h0.1, (s3_bd hd hN hM (inv_pos.mpr hlam)).1⟩,
   fun u => by simpa [s3_q] using h0.2.1 u⟩
private lemma roundSphere_rawMetric_eq {d : ℕ} (hd : 2 ≤ d) (u : Fin d → ℝ) :
    (expShiftJac u).transpose * (roundSphere d hd).metric (stereoSouthChart d) (expShift u) *
      expShiftJac u = roundRawMetric d u ∧
    (expShiftJac u).transpose * (roundSphere d hd).metric (stereoNorthChart d) (expShift u) *
      expShiftJac u = roundRawMetric d u :=
 ⟨by simpa [roundSphere, mkSphereMetric, shiftMetric, s3_2] using
     (s3_ad u (roundRawMetric d u)).1,
  by simpa [roundSphere, mkSphereMetric, (s3_al d).symm, shiftMetric,
       s3_2] using (s3_ad u (roundRawMetric d u)).1⟩
private theorem s3_mob_diffeo_p {d : ℕ} (hd : 2 ≤ d)
    {lam : ℝ} (hlam : 0 < lam) :
    IsClosedManifold (roundSphere d hd) ∧
    s3_hasStereo d (roundSphere d hd) ∧
    IsSmoothOrientedDiffeo (roundSphere d hd) (roundSphere d hd) (mobiusDilation d lam) ∧
    IsSmoothConformalImmersion (roundSphere d hd) (roundSphere d hd) (mobiusDilation d lam) ∧
    mobiusDilation d lam (southPole d) = southPole d ∧
    mobiusDilation d lam (northPole d) = northPole d := by
 have he : s3_A d (s3_R d hd) := rfl; have hf : 1 ≤ d := by omega
 have mc := s3_mc (d := d) hlam
 obtain ⟨h7, ha⟩ := mobiusDilation_diffeo_any hf he he hlam
 have h9 : ∀ {μ : ℝ}, 0 < μ → ∀ u : s3_V d, s3_1 (roundRawMetric d u) (roundRawMetric d (μ • u)) (μ
     • 1) = 0 := fun {μ} hμ u => by
   have hc := (s3_g u).ne'; have hb := (s3_g (μ • u)).ne'
   refine (s3_d hf ((s3_roundSphere_ok hd).1 _) ((s3_roundSphere_ok hd).1 _) _).mpr (Or.inr
     ⟨by simp [pow_pos hμ d], μ * (1 + ∑ k, u k ^ 2) / (1 + ∑ k, (μ • u) k ^ 2),
       div_pos (mul_pos hμ (s3_g u)) (s3_g _), ?_⟩)
   simp only [roundRawMetric, transpose_smul, transpose_one, Matrix.mul_smul, Matrix.mul_one,
     smul_smul]; congr 1; field_simp
 refine ⟨s3_ay he, he, h7, ⟨h7.choose_spec.2.2.1.1, fun x h3 h5 h1 h4 h6 h2
   => ?_⟩, mc.2.2.2.1, mc.2.2.2.2.1⟩
 have h8 : s3_Y (s3_R d hd) (s3_R d hd) (s3_D d lam) x = 0 := if hx : x.1 0 = 1 then by
     rw [(s3_un x).mpr hx]; change s3_Y _ _ _ (s3_3 d) = 0; rw [← s3_ac d, (s3_bd hf he he
       hlam).2.2 0, s3_q]
     simpa only [s3_R, s3_F, s3_E, s3_N, (roundSphere_rawMetric_eq hd _).2] using h9 (inv_pos.mpr
       hlam) 0
   else by
     rw [← s3_sr hx, show s3_Y _ _ _ _ = _ from ha _]
     simpa only [s3_R, s3_F, s3_E, s3_U, (roundSphere_rawMetric_eq hd _).1] using h9 hlam _
 have hg := h7.choose_spec.2.2.1
 dsimp only [s3_Y] at h8; rw [pointwiseDistortion_eq_chart _ _ hg.1.1.continuousAt h5 h1 h6 h2
   ((hg.1.2 x h3 h5 h1 h4 h6 h2).1.differentiableWithinAt (by simp))] at h8
 exact (((s3_d hf ((s3_R d hd).metric_posDef h3 h5 _ (s3_9 h3 h1)) ((s3_R d hd).metric_posDef h4 h6
     _
     (s3_9 h4 h2)) _).mp h8).resolve_left fun h0 => by
   have : Nonempty (Fin d) := ⟨⟨0, hf⟩⟩
   linarith [h0 ▸ hg.2 x h3 h5 h1 h4 h6 h2, det_zero (n := Fin d) (R := ℝ)]).2
private lemma s3_be {d : ℕ} (hd : 1 ≤ d) {G0 : s3_M d} (hG : G0.PosDef) : ∃ (F G : s3_V d → s3_V d)
   (r0 m : ℝ), 0 < r0 ∧ r0 < 1 ∧ 0 < m ∧ ContDiff ℝ s3_7 F ∧ ContDiff ℝ s3_7 G ∧ LeftInverse G F ∧
     RightInverse G F ∧ F 0 = 0 ∧
     (∀ u, 0 < (s3_8 F u).det) ∧
     (∀ u, 0 < (s3_8 G u).det) ∧
     (∀ u, ∑ k, u k ^ 2 ≤ r0 ^ 2 → F u = (s3_0 hG (1 / 2)).mulVec u) ∧
     (∀ u, 1 ≤ ∑ k, u k ^ 2 → F u = u ∧ G u = u) ∧
     (∀ u, m ^ 2 * ∑ k, u k ^ 2 ≤ ∑ k, F u k ^ 2) := by
 let Q : s3_M d := hG.1.eigenvectorUnitary; have Q1 := eigenvectorUnitary_transpose_mul hG.1
 have Q2 := eigenvectorUnitary_mul_transpose hG.1
 have hO : ∀ {R : s3_M d}, Rᵀ * R = 1 → ∀ v, ∑ k, (R.mulVec v) k ^ 2 = ∑ k, v k ^ 2 := fun {R} hR v
     => by
   have : dotProduct (R.mulVec v) (R.mulVec v) = dotProduct v v := by
     rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, mulVec_mulVec, hR, one_mulVec]
   simpa only [dotProduct, sq] using this
 have Qn : ∀ v, ∑ k, (Qᵀ.mulVec v) k ^ 2 = ∑ k, v k ^ 2 := hO (by rwa [transpose_transpose])
 let ev := hG.1.eigenvalues; have he : ∀ i, 0 < ev i := hG.eigenvalues_pos
 let a : s3_V d := fun i => log (ev i) / 2
 have ne : (univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, mem_univ _⟩
 set A := univ.sup' ne (fun i => |a i|) + 1
 have aA : ∀ i, |a i| ≤ A := fun i =>
   (le_sup' (fun j => |a j|) (mem_univ i)).trans ((lt_add_one _).le)
 have : 0 ≤ univ.sup' ne (fun i => |a i|) := (abs_nonneg _).trans (le_sup' (fun j
   => |a j|) (mem_univ ⟨0, hd⟩))
 set m := univ.inf' ne fun i => min 1 (√(ev i))
 have hm : 0 < m := (lt_inf'_iff ne).mpr fun i _ => lt_min one_pos (sqrt_pos.mpr (he i))
 have ml : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, m ≤ exp (t * a i) := fun t ht i =>
   (inf'_le _ (mem_univ i)).trans (if h1 : 1 ≤ ev i then (min_le_left _ _).trans (one_le_exp
     (mul_nonneg ht.1 (div_nonneg (log_nonneg h1) zero_le_two)))
     else (min_le_right _ _).trans (by
       rw [sqrt_eq_rpow, rpow_def_of_pos (he i), exp_le_exp]
       have h5 := mul_le_mul_of_nonpos_right ht.2 (log_nonpos (he i).le (le_of_not_ge h1))
       dsimp only [a]; linarith))
 obtain ⟨K, Kp, hK⟩ : ∃ K : ℝ, 0 < K ∧ ∀ z, |deriv radialCutoff z| ≤ K := by
   obtain ⟨z0, -, hz⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
     (continuous_abs.comp (radialCutoff_contDiff.continuous_deriv (s3_6))).continuousOn
   refine ⟨|deriv radialCutoff z0| + 1, by positivity, fun z => ?_⟩
   by_cases hm : z ∈ Set.Icc (0 : ℝ) 1
   · exact (hz hm).trans ((lt_add_one _).le)
   · have h4 : deriv radialCutoff z = 0 := if h0 : z ≤ 0 then
         (EventuallyEq.deriv_eq (s3_em (Iio_mem_nhds (h0.trans_lt (by norm_num))) fun _ (w : _ < _)
           => radialCutoff_eq_one w.le)).trans (deriv_const _ _)
       else (EventuallyEq.deriv_eq (s3_em (Ioi_mem_nhds (lt_trans (by norm_num) (lt_of_not_ge
             fun h1 => hm ⟨le_of_not_ge h0, h1⟩)))
           fun _ (w : _ < _) => radialCutoff_eq_zero w.le)).trans (deriv_const _ _)
     rw [h4, abs_zero]; positivity
 set T := 4 * K * A + 1; have hT : 0 < T := by positivity
 have KA : 2 * K * A / T ≤ 1 / 2 := by rw [div_le_div_iff₀ hT zero_lt_two]; linarith
 set r0 := exp (-(T / 2)); let g : ℝ → ℝ := fun x => 1 - radialCutoff (-x / T)
 have gd : ∀ x, HasDerivAt g (deriv radialCutoff (-x / T) / T) x := fun x =>
   ((hasDerivAt_const x (1 : ℝ)).sub ((radialCutoff_contDiff.differentiable (by simp) _
     ).hasDerivAt.comp x ((hasDerivAt_neg x).div_const T))).congr_deriv (by ring)
 have gl : ∀ x y, |g x - g y| ≤ K / T * |x - y| := fun x y => by
   simpa [norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (fun z _
     => (gd z).differentiableAt) (fun z _ => by
       rw [(gd z).deriv, norm_eq_abs, abs_div, abs_of_pos hT]
       exact s3_dv (hK _) hT.le) convex_univ trivial trivial
 let q : s3_V d → ℝ := fun v => if ∑ k, v k ^ 2 ≤ r0 ^ 2 then 1 else g (log (∑ k, v k ^ 2))
 have qn : ∀ v, v ≠ 0 → q v = g (log (∑ k, v k ^ 2)) := fun v hv => by
   dsimp [q]; split_ifs with h; swap; · rfl
   have hl := log_le_log (s3_np hv) h; dsimp only [r0] at *; rw [sq, ← exp_add, log_exp] at hl
   simp [g, radialCutoff_eq_zero ((by norm_num : (3 / 4 : ℝ) ≤ 1).trans ((one_le_div hT).mpr (show
     T ≤ -log (∑ k, v k ^ 2) by linarith)))]
 have qs : ContDiff ℝ s3_7 q := contDiff_iff_contDiffAt.mpr fun v =>
   if h0 : v = 0 then h0 ▸ contDiffAt_const.congr_of_eventuallyEq (s3_em ((s3_i _).mem_nhds
     (by simp [r0, exp_pos])) fun _ (hv : _ < _) => if_pos hv.le)
   else (contDiffAt_const.sub (radialCutoff_contDiff.contDiffAt.comp v ((((s3_j d).contDiffAt.log
     (s3_np h0).ne').neg).div_const T))
     ).congr_of_eventuallyEq (s3_em (isOpen_ne.mem_nhds h0) fun _ hx => qn _ hx)
 have qm : ∀ v, q v ∈ Set.Icc (0 : ℝ) 1 := fun v => by
   dsimp [q, g]; split_ifs
   · exact ⟨zero_le_one, le_rfl⟩
   · exact ⟨sub_nonneg.mpr (radialCutoff_le_one _), sub_le_self _ (radialCutoff_nonneg _)⟩
 have qd : ∀ v, |∑ k, a k * v k * fderiv ℝ q v (Pi.single k 1)| ≤ 1 / 2 := fun v => by
   by_cases hv : v = 0; · simp [hv]
   set s := ∑ k, v k ^ 2; have hs := s3_np hv
   have fd := ((gd (log s)).comp_hasFDerivAt v ((s3_o v).log hs.ne')).congr_of_eventuallyEq (s3_em
     (isOpen_ne.mem_nhds hv) fun _ hx => qn _ hx)
   have h1 : ∀ k, a k * v k * fderiv ℝ q v (Pi.single k 1) = 2 * deriv radialCutoff (-log s / T) /
       (T * s) * (a k * v k ^ 2) := fun k => by
     rw [fd.fderiv]; simp only [_root_.smul_apply, _root_.sum_apply, proj_apply, Pi.single_apply,
       smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
     have := hs.ne'; have := hT.ne'; dsimp only [s] at *; field_simp
   simp_rw [h1, ← mul_sum]
   have sm : |∑ k, a k * v k ^ 2| ≤ A * s := (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _
     => by rw [abs_mul, abs_of_nonneg (sq_nonneg (v k))]; exact
       s3_mr (aA k) (sq_nonneg _)).trans_eq (mul_sum _ _ _).symm)
   rw [abs_mul, abs_div, abs_mul, abs_of_pos zero_lt_two, abs_of_pos (mul_pos hT hs)]
   exact ((mul_le_mul (s3_dv (s3_ml (hK _) zero_le_two) (by positivity)) sm (abs_nonneg _)
     (by positivity)).trans_eq
     (by have := hs.ne'; have := hT.ne'; field_simp; ring)).trans KA
 let P : s3_V d → s3_V d := fun v k => exp (q v * a k) * v k
 have Ps : ContDiff ℝ s3_7 P := contDiff_pi.mpr fun k =>
   (contDiff_exp.comp (qs.mul contDiff_const)).mul (contDiff_apply ℝ ℝ k)
 have Pd : ∀ v, 0 < (s3_8 P v).det := fun v => by
   let w : s3_V d := fun j => fderiv ℝ q v (Pi.single j 1)
   let M : ℝ → s3_M d := fun c => of fun i j =>
     (if i = j then 1 else 0) + c * (a i * v i) * w j
   have M1 : s3_8 P v = diagonal (fun i => exp (q v * a i)) * M 1 := Matrix.ext fun i j => by
     have h1 := (((qs.differentiable (by simp) v).hasFDerivAt.mul_const (a i)).exp).mul (s3_p
       i).hasFDerivAt
     have := congrArg (· (Pi.single j 1)) (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d
       => ℝ) i).hasFDerivAt.comp v
       (Ps.differentiable (by simp) v).hasFDerivAt).unique h1)
     simp only [ContinuousLinearMap.comp_apply, proj_apply, _root_.add_apply, _root_.smul_apply,
       smul_eq_mul, Pi.single_apply, diagonal_mul, M, of_apply, w] at this ⊢
     change fderiv ℝ P v (Pi.single j 1) i = _; rw [this]; ring
   have n0 : ∀ c ∈ Set.Icc (0 : ℝ) 1, (M c).det ≠ 0 := fun c hc h0 => by
     obtain ⟨h, hn, hv⟩ := exists_mulVec_eq_zero_iff.mpr h0; set b := ∑ j, w j * h j
     have hi : ∀ i, h i = -(c * b) * (a i * v i) := fun i => by
       have h2 := congrFun hv i
       simp only [M, mulVec, dotProduct, of_apply, Pi.zero_apply, add_mul, sum_add_distrib,
         ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ,
         ↓reduceIte, mul_assoc, ← mul_sum] at h2; linarith
     have hb : b = -(c * b) * ∑ i, a i * v i * w i := (sum_congr rfl fun i _
       => by rw [hi i]; ring).trans (mul_sum _ _ _).symm
     have b0 := (mul_eq_zero.mp (show b * (1 + c * ∑ i, a i * v i * w i) = 0 by linarith)
       ).resolve_right (by linarith [s3_ml (abs_le.mp (qd v)).1 hc.1, hc.2])
     exact hn (funext fun i => by simp [hi i, b0])
   rw [M1, det_mul, det_diagonal]
   refine mul_pos (prod_pos fun _ _ => exp_pos _) (by
     by_contra hl; obtain ⟨c, hc, c0⟩ := intermediate_value_Icc' zero_le_one (Continuous.matrix_det
       (s3_cm fun i j => by dsimp [M]; fun_prop)).continuousOn
       ⟨le_of_not_gt hl, by rw [show M 0 = 1 by ext; simp [M, one_apply]]; simp⟩
     exact n0 c hc c0)
 have Pj : Injective P := fun v1 v2 h3 => by
   have z0 : ∀ {v}, P v = 0 → v = 0 := fun h => funext fun k =>
     (mul_eq_zero.mp (congrFun h k)).resolve_left (exp_pos _).ne'
   by_cases h1 : v1 = 0; · exact h1.trans (z0 (funext fun k => by
     simpa [P, h1] using congrFun h3.symm k)).symm
   set w := P v1; have hw : w ≠ 0 := fun h => h1 (z0 h)
   have h2 : v2 ≠ 0 := fun h => hw (funext fun k => by simpa [P, h] using congrFun h3 k)
   let S : ℝ → ℝ := fun t => ∑ k, exp (-(2 * t * a k)) * w k ^ 2
   have Sp : ∀ t, 0 < S t := fun t => by
     obtain ⟨k, hk⟩ := ne_iff.mp hw
     exact lt_of_lt_of_le (mul_pos (exp_pos _) (sq_pos_of_ne_zero hk)) (single_le_sum (f := fun j
       => exp (-(2 * t * a j)) * w j ^ 2) (fun _ _ => by positivity) (mem_univ k))
   have Sl : ∀ s t, log (S s) - log (S t) ≤ 2 * A * |s - t| := fun s t => by
     rw [← log_div (Sp s).ne' (Sp t).ne', ← log_exp (2 * A * |s - t|)]
     refine log_le_log (div_pos (Sp s) (Sp t)) ((div_le_iff₀ (Sp t)).mpr ?_)
     rw [mul_sum]; refine sum_le_sum fun k _ => ?_
     rw [← mul_assoc, ← exp_add]; refine s3_mr (exp_le_exp.mpr ?_) (sq_nonneg _)
     have : |t - s| * |a k| ≤ |s - t| * A := abs_sub_comm s t ▸ s3_ml (aA k) (abs_nonneg _)
     linarith [(le_abs_self ((t - s) * a k)).trans_eq (abs_mul _ _)]
   have rc : ∀ {v}, v ≠ 0 → P v = w → (∀ k, v k = exp (-(q v * a k)) * w k) ∧ q v = g (log (S (q
       v))) := fun {v} vn vw => by
     have hk : ∀ k, v k = exp (-(q v * a k)) * w k := fun k => by
       rw [← vw]; dsimp [P]; rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
     exact ⟨hk, (qn v vn).trans (congrArg (g ∘ log) (sum_congr rfl fun k _ => by
       rw [hk k, mul_pow, sq (exp _), ← exp_add]; congr 2; ring))⟩
   obtain ⟨k1, t1⟩ := rc h1 rfl; obtain ⟨k2, t2⟩ := rc h2 h3.symm
   have fl := abs_sub_le_iff.mpr ⟨Sl (q v1) (q v2), by rw [abs_sub_comm]; exact Sl (q v2) (q v1)⟩
   have le : |q v1 - q v2| ≤ 1 / 2 * |q v1 - q v2| := by
     conv_lhs => rw [t1, t2]
     exact ((gl _ _).trans (s3_ml fl (by positivity))).trans ((s3_mr KA (abs_nonneg _)).trans_eq'
       (by ring))
   have te : q v1 = q v2 := sub_eq_zero.mp (abs_eq_zero.mp (by linarith [abs_nonneg (q v1 - q
     v2)]))
   ext k; rw [k1 k, k2 k, te]
 have Pu : Surjective P := fun w => by
   let c : ℝ → s3_V d := fun t k => exp (-(t * a k)) * w k
   obtain ⟨t, -, ht⟩ := intermediate_value_Icc (f := fun s => s - q (c s)) zero_le_one
     (continuous_id.sub (qs.continuous.comp (by fun_prop))).continuousOn
     (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith [(qm (c 0)).1], by linarith [(qm (c 1)).2]⟩)
   exact ⟨c t, funext fun k => by
     dsimp at ht; dsimp [P]; rw [show q (c t) = t by linarith]; dsimp [c]
     rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]⟩
 let F : s3_V d → s3_V d := fun u => Q.mulVec (P (Qᵀ.mulVec u))
 have Fs : ContDiff ℝ s3_7 F := (s3_4 Q).contDiff.comp (Ps.comp (s3_4 Qᵀ).contDiff)
 have Fd : ∀ u, 0 < (s3_8 F u).det := fun u => by
   have fd : HasFDerivAt F _ u := (s3_4 Q).hasFDerivAt.comp u ((Ps.differentiable (by simp)
     _).hasFDerivAt.comp u (s3_4 Qᵀ).hasFDerivAt)
   dsimp only [s3_8]; rw [fd.fderiv]; change 0 < (toMatrix' (LinearMap.comp _ (LinearMap.comp _
     _))).det
   simp only [toMatrix'_comp, s3_ct, s3_tl, det_mul]
   rw [← mul_assoc, mul_right_comm, ← det_mul, Q2, det_one, one_mul]; exact Pd _
 have Fj : Injective F := fun _ _ h => s3_e Q2 (Pj (s3_e Q1 h))
 let eF := Equiv.ofBijective F ⟨Fj, fun y => let ⟨v, hv⟩ := Pu (Qᵀ.mulVec y)
   ⟨Q.mulVec v, by
     dsimp only [F]; rw [mulVec_mulVec, Q1, one_mulVec, hv, mulVec_mulVec, Q2, one_mulVec]⟩⟩
 let G : s3_V d → s3_V d := eF.symm; have hR : ∀ z, F (G z) = z := eF.right_inv
 have Gs : ContDiff ℝ s3_7 G := contDiff_iff_contDiffAt.mpr fun y => by
   let u := G y; let M := s3_8 F u; have Mu : IsUnit M.det := isUnit_iff_ne_zero.mpr (Fd u).ne'
   have iv : ∀ {A B} (f : (s3_V d) →ₗ[ℝ] Fin d → ℝ) (g : (s3_V d) →ₗ[ℝ] Fin d → ℝ), f.toMatrix' = A
       → g.toMatrix' = B → A * B = 1 → f.comp g = LinearMap.id :=
     fun f g hA hB h => LinearMap.ext fun v => by
       rw [← toMatrix'_mulVec, toMatrix'_comp, hA, hB, h, one_mulVec]; rfl
   let f' : (s3_V d) ≃L[ℝ] (s3_V d) := (LinearEquiv.ofLinearMap (fderiv ℝ F u).toLinearMap
     (toLin' M⁻¹) (iv _ _ rfl (s3_tl _) (M.mul_nonsing_inv Mu))
     (iv _ _ (s3_tl _) rfl (M.nonsing_inv_mul Mu))).toContinuousLinearEquiv
   have st : HasStrictFDerivAt F (f' : (s3_V d) →L[ℝ] (s3_V d)) u :=
     Fs.contDiffAt.hasStrictFDerivAt' (Fs.differentiable (by simp) u).hasFDerivAt (by simp)
   exact hR y ▸ (Fs.contDiffAt.to_localInverse st.hasFDerivAt (by simp)).congr_of_eventuallyEq
     (EventuallyEq.symm (st.eventually_right_inverse.mono fun z hz =>
       Fj (hz.trans (hR z).symm)))
 have Gd : ∀ y, 0 < (s3_8 G y).det := fun y => by
   have eq := (((Fs.differentiable (by simp) _).hasFDerivAt.comp y (Gs.differentiable (by simp)
     y).hasFDerivAt).unique
     ((show F ∘ G = id from funext hR).symm ▸ hasFDerivAt_id y))
   have h4 : (toMatrix' ((fderiv ℝ F (G y)).toLinearMap.comp (fderiv ℝ G y).toLinearMap)).det = 1
       := by
     rw [show (fderiv ℝ F (G y)).toLinearMap.comp (fderiv ℝ G y).toLinearMap = ((fderiv ℝ F (G
       y)).comp (fderiv ℝ G y)).toLinearMap from rfl, eq]; simp
   rw [toMatrix'_comp, det_mul] at h4; exact pos_of_mul_pos_right (by linarith) (Fd _).le
 have Fo : ∀ u, 1 ≤ ∑ k, u k ^ 2 → F u = u := fun u hu => by
   set v := Qᵀ.mulVec u; have v1 : 1 ≤ ∑ k, v k ^ 2 := (Qn u).symm ▸ hu
   have h0 : q v = 0 := (qn v fun h => by norm_num [h] at v1).trans (sub_eq_zero.mpr
     (radialCutoff_eq_one ((div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (log_nonneg v1))
       hT.le).trans (by norm_num))).symm)
   dsimp only [F]; rw [show P (Qᵀ.mulVec u) = v from funext fun k => by
     simp [P, v, h0], mulVec_mulVec, Q2, one_mulVec]
 refine ⟨F, G, r0, m, exp_pos _, exp_lt_one_iff.mpr (by linarith), hm, Fs, Gs, eF.left_inv, hR,
   by simp [F, show P 0 = 0 by ext k; simp [P]], Fd, Gd, fun u hu => ?_,
   fun u hu => ⟨Fo u hu, Fj ((hR u).trans (Fo u hu).symm)⟩, fun u => ?_⟩
 · have Pv : P (Qᵀ.mulVec u) = (diagonal fun k => ev k ^ (1 / 2 : ℝ)).mulVec (Qᵀ.mulVec u) :=
       funext fun k => by
     simp only [P, q, if_pos ((Qn u).symm ▸ hu), one_mul, mulVec_diagonal, rpow_def_of_pos (he k),
       a]; congr 2; ring
   dsimp only [F, s3_0, posDefRpow]; rw [Pv, mulVec_mulVec, mulVec_mulVec, s3_ma]
 · rw [hO Q1, ← Qn u, mul_sum]; refine sum_le_sum fun k _ => ?_
   rw [mul_pow]; exact s3_mr (pow_le_pow_left₀ hm.le (ml _ (qm _) k) 2) (sq_nonneg _)
private lemma distToCO_lipschitz_at_whitened {d : ℕ} (hd : 1 ≤ d)
    {G : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} (hG_pd : ∀ u, (G u).PosDef)
    (hG_sm : ∀ i j : Fin d, ContDiff ℝ (⊤ : ℕ∞) (fun u => G u i j)) :
    ∃ (r₁ C₁ : ℝ), 0 < r₁ ∧ r₁ < 1 ∧ 0 < C₁ ∧
      ∀ u : Fin d → ℝ, ∑ k : Fin d, u k ^ 2 ≤ r₁ ^ 2 →
        distToCO (G u) 1 (posDefRpow (hG_pd 0) (1 / 2)) ≤
          C₁ * Real.sqrt (∑ k : Fin d, u k ^ 2) := by
 let _ := hd; let P0 := s3_0 (hG_pd 0) (-(1 / 2)); let P := s3_0 (hG_pd 0) (1 / 2)
 have hP : P * P0 = 1 := by rw [posDefRpow_mul]; norm_num; exact posDefRpow_zero _
 let A : s3_V d → s3_M d := fun u => P0ᵀ * G u * P0
 have A0 : A 0 = 1 := by
   rw [show A 0 = s3_0 (hG_pd 0) (-(1 / 2)) * s3_0 (hG_pd 0) 1 * s3_0 (hG_pd 0) (-(1 / 2)) by
     simp [A, P0, s3_0, posDefRpow_transpose, posDefRpow_one],
     posDefRpow_mul, posDefRpow_mul]; norm_num; exact posDefRpow_zero _
 have As : ∀ i j, ContDiff ℝ s3_7 (fun u => A u i j) := fun i j => by
   simp only [A, mul_apply, transpose_apply]
   exact ContDiff.sum fun b _ => (ContDiff.sum fun a _ => contDiff_const.mul (hG_sm a b)).mul
     contDiff_const
 have Ap : ∀ u, (A u).PosDef := fun u => (hG_pd u).conjTranspose_mul_mul_same (s3_e hP)
 choose J _ hJ using fun i j =>
   (isCompact_closedBall (0 : s3_V d) 1).exists_isMaxOn ⟨0, mem_closedBall_self zero_le_one⟩
     (continuous_norm.comp ((As i j).continuous_fderiv (by simp))).continuousOn
 let K : Fin d → s3_V d := fun i j => ‖fderiv ℝ (fun u => A u i j) (J i j)‖ + 1
 have lp : ∀ i j u, ∑ k, u k ^ 2 ≤ 1 → |A u i j - (1 : Matrix _ _ ℝ) i j| ≤ K i j * √(∑ k, u k ^ 2)
     := fun i j u hu => by
   have hm := Convex.norm_image_sub_le_of_norm_fderiv_le (s := closedBall 0 1) (fun w _
     => (As i j).differentiable (by simp) w)
     (fun _ hw => (hJ i j hw).trans ((lt_add_one _).le))
     (convex_closedBall 0 1) (mem_closedBall_self zero_le_one) (s3_k hu)
   rw [A0, sub_zero, norm_eq_abs] at hm
   exact hm.trans (s3_ml ((pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr fun k
     => norm_eq_abs (u k) ▸ sqrt_sq_eq_abs (u k) ▸ sqrt_le_sqrt (single_le_sum (fun _ _
       => sq_nonneg _) (mem_univ k))) (add_nonneg (norm_nonneg _) zero_le_one))
 set L := √(∑ i, ∑ j, K i j ^ 2) + 1; have hL : 0 < L := by positivity
 set r := min (1 / 2) (1 / (2 * L)); have hr : 0 < r := by positivity
 refine ⟨r, 2 * L, hr, (min_le_left _ _).trans_lt (by norm_num), by positivity, fun u hu => ?_⟩
 have u1 : ∑ k, u k ^ 2 ≤ 1 := hu.trans (by nlinarith [min_le_left (1 / 2) (1 / (2 * L))])
 have fr : ∑ i, ∑ j, (A u i j - (1 : Matrix _ _ ℝ) i j) ^ 2 ≤ L ^ 2 * ∑ k, u k ^ 2 := (((sum_le_sum
   fun i _ => sum_le_sum fun j _ =>
     (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (lp i j u u1) 2)).trans_eq
     (by simp_rw [mul_pow, sq_sqrt (s3_f u), ← sum_mul])).trans
     (s3_mr (sq_sqrt (frobSq_nonneg K) ▸ pow_le_pow_left₀ (sqrt_nonneg _) ((lt_add_one _).le) 2)
       (s3_f u)))
 have f4 : ∑ i, ∑ j, (A u i j - (1 : Matrix _ _ ℝ) i j) ^ 2 ≤ 1 / 4 := by
   have : L * r ≤ 1 / 2 := (s3_ml (min_le_right _ _) hL.le).trans_eq
     (by have := hL.ne'; field_simp)
   exact (fr.trans (s3_ml hu (sq_nonneg L))).trans (by nlinarith [mul_nonneg hL.le hr.le])
 have ci : ∀ {M J1 : s3_M d}, 0 < J1.det → ∀ X,
     s3_1 M 1 X = s3_1 (J1ᵀ * M * J1) 1 (X * J1) := fun {M J1} h1 X => by
   have h := distToCO_chart_invariant (G := M) (H := 1) h1
     (by simp : (0:ℝ) < (1 : Matrix _ _ ℝ).det) X
   rwa [transpose_one, Matrix.mul_one, Matrix.mul_one, inv_one, Matrix.one_mul, eq_comm] at h
 let B := s3_0 (Ap u) (-(1 / 2))
 have AB : Bᵀ * A u * B = 1 := by
   dsimp only [B, s3_0]; rw [posDefRpow_transpose]; have h2 := posDefRpow_mul (Ap u) (-(1 / 2)) 1
   rw [posDefRpow_one] at h2; change s3_0 (Ap u) (-(1 / 2)) * A u * s3_0 (Ap u) (-(1 / 2)) = 1
   dsimp only [s3_0]; rw [h2, posDefRpow_mul]; norm_num; exact posDefRpow_zero _
 dsimp only [P, s3_0, s3_1] at ci ⊢; rw [ci (posDefRpow_det_pos (hG_pd 0) (-(1 / 2))) P, hP, ci
   (posDefRpow_det_pos (Ap u) (-(1 / 2))) 1, AB, Matrix.one_mul]
 let Q : s3_M d := (Ap u).1.eigenvectorUnitary
 have Q2 := eigenvectorUnitary_mul_transpose (Ap u).1
 have Q1 := eigenvectorUnitary_transpose_mul (Ap u).1; let ev := (Ap u).1.eigenvalues
 have sb : ∀ f : s3_V d, Q * diagonal f * Qᵀ - 1 = Q * diagonal (fun k
     => f k - 1) * Qᵀ := fun f => by
   conv_lhs => arg 2; rw [show (1 : Matrix _ _ ℝ) = Q * 1 * Qᵀ by rw [Matrix.mul_one, Q2]]
   rw [← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2; ext a b; by_cases h : a = b <;> simp [h]
 have sp := (Ap u).1.spectral_theorem
 rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
   conjTranspose_eq_transpose_of_trivial] at sp
 have tr : ∀ f, trace ((Q * diagonal f * Qᵀ)ᵀ * (Q * diagonal f * Qᵀ)) = ∑ k, f k ^ 2 := fun f
     => by
   simp only [transpose_mul, transpose_transpose, diagonal_transpose, s3_ma]
   rw [← s3_ma Qᵀ, Q1, Matrix.one_mul, ← s3_ma (diagonal f), diagonal_mul_diagonal, trace_mul_comm
     Q, s3_ma, Q1, Matrix.mul_one,
     trace_diagonal]; simp only [sq]
 have Ae : ∑ k, (ev k - 1) ^ 2 = ∑ i, ∑ j, (A u i j - (1 : Matrix _ _ ℝ) i j) ^ 2 := (tr
   _).symm.trans (((congrArg (· - 1) (by simpa [Q, ev, comp_def] using sp)).trans (sb ev)) ▸
     (frobSq_eq_trace (A u - 1)).symm)
 have Bl : ∑ k, (ev k ^ (-(1 / 2 : ℝ)) - 1) ^ 2 ≤ 4 * ∑ k, (ev k - 1) ^ 2 := by
   rw [mul_sum]; refine sum_le_sum fun k _ => ?_
   have hk := (single_le_sum (fun j _ => sq_nonneg (ev j - 1)) (mem_univ k)).trans (Ae.trans_le f4)
   have sv : 1 / 2 ≤ √(ev k) := le_sqrt_of_sq_le (by nlinarith)
   rw [show ev k ^ (-(1 / 2 : ℝ)) - 1 = (1 - ev k) / (√(ev k) * (1 + √(ev k))) by
     rw [rpow_neg (by nlinarith), ← sqrt_eq_rpow]; have : √(ev k) ≠ 0 := by linarith
     have : 1 + √(ev k) ≠ 0 := by linarith
     field_simp; linarith [sq_sqrt (show 0 ≤ ev k by nlinarith)],
     div_pow, div_le_iff₀ (by positivity)]
   have h1 : 1 / 4 ≤ (√(ev k) * (1 + √(ev k))) ^ 2 := by
     have : 1 / 2 ≤ √(ev k) * (1 + √(ev k)) := by nlinarith
     nlinarith
   nlinarith [s3_ml h1 (sq_nonneg (ev k - 1))]
 refine (csInf_le (distToCO_bddBelow 1 1 B) ⟨1, ⟨by simp, 1, one_pos, by simp⟩, rfl⟩).trans ?_
 unfold homDist; rw [inv_one, Matrix.one_mul, Matrix.mul_one]; dsimp only [B, s3_0, posDefRpow]
 rw [sb _, tr]
 exact (sqrt_le_sqrt (Bl.trans (s3_ml (Ae.trans_le fr) (by norm_num)))).trans_eq
   (by rw [show 4 * (L ^ 2 * ∑ k, u k ^ 2) = (2 * L) ^ 2 * ∑ k, u k ^ 2 by ring,
         sqrt_mul (sq_nonneg _), sqrt_sq (mul_nonneg zero_le_two hL.le)])
private lemma s3_bf {d : ℕ} {p r : ℝ} (h0 : 0 < p) (hr : 0 < r) :
   let f := fun y : s3_V d => (1 + ∑ k, y k ^ 2) ^ (-(p / 2))
   (∫ y in { y : s3_V d | ∑ k, y k ^ 2 < r ^ 2 }, f y) ≤ (∫ y in { y : s3_V d | ∑ k, y k ^ 2 < (r /
     2) ^ 2 }, f y) + ((volume { y : s3_V d | ∑ k, y k ^ 2 < 1 }).toReal + 1) * (2 : ℝ) ^ p * r ^
         ((d : ℝ) - p) := by
 intro f; set W := (volume { y : s3_V d | ∑ k, y k ^ 2 < 1 }).toReal + 1
 let B := { y : s3_V d | ∑ k, y k ^ 2 < (r / 2) ^ 2 }
 let S := { y : s3_V d | (r / 2) ^ 2 ≤ ∑ k, y k ^ 2 ∧ ∑ k, y k ^ 2 < r ^ 2 }
 have Sm : MeasurableSet S := (isClosed_le s3_cc (s3_h d)).measurableSet.inter (s3_bm d (r ^ 2))
 have Sf := (measure_mono fun _ (h : _ ∈ S) => h.2).trans_lt (s3_bt d _)
 have Si := (s3_r (d := d) (half_pos h0).le (r ^ 2)).mono_set fun _ (h : _ ∈ S) => h.2
 have dj : Disjoint B S := disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h2.1 h1
 have un : { y : s3_V d | ∑ k, y k ^ 2 < r ^ 2 } = B ∪ S := Set.ext fun y =>
   ⟨fun h => (lt_or_ge (∑ k, y k ^ 2) ((r / 2) ^ 2)).imp id fun h1 => ⟨h1, h⟩, fun h
     => h.elim (fun (h1 : _ < (r / 2) ^ 2) => h1.trans (by nlinarith)) And.right⟩
 rw [un, setIntegral_union dj Sm (s3_r (half_pos h0).le _) Si]
 refine add_le_add_right (((setIntegral_mono_on Si (show IntegrableOn (fun _
   => (r / 2) ^ (-p)) S from integrableOn_const Sf.ne) Sm fun _ hy => ?_).trans_eq
   (by rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real])).trans ?_) _
 · rw [show (r / 2) ^ (-p) = ((r / 2) ^ 2) ^ (-(p / 2)) by
     rw [← s3_rc, ← rpow_mul (half_pos hr).le]; congr 1; ring]
   exact rpow_le_rpow_of_nonpos (sq_pos_of_pos (half_pos hr)) (hy.1.trans (lt_one_add _).le)
     (neg_nonpos.mpr (half_pos h0).le)
 · refine (s3_mr ((toReal_mono (s3_bt d _).ne (measure_mono fun _ h => h.2)).trans (show _ ≤ W * r
       ^ (d : ℝ) by
         rw [fin_ball_volume_toReal d hr, mul_comm, ← s3_rc]
         exact s3_mr ((lt_add_one _).le) (by positivity)))
     (by positivity)).trans_eq ?_
   rw [div_rpow hr.le zero_le_two, div_eq_mul_inv, rpow_neg zero_le_two, inv_inv, show W * r ^ (d :
     ℝ) * (r ^ (-p) * (2 : ℝ) ^ p) = W * (2 : ℝ) ^ p * (r ^ (d : ℝ) * r ^ (-p))
       by ring, ← Real.rpow_add hr, ← sub_eq_add_neg]
private lemma subcritical_ball_integral_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ}
    (hp0 : 0 < p) (hp : p < (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      (∫ y : Fin d → ℝ in { y | ∑ k : Fin d, y k ^ 2 < R ^ 2 },
        (1 + ∑ k : Fin d, y k ^ 2) ^ (-(p / 2))) ≤ C * R ^ ((d : ℝ) - p) := by
 let _ := hd; set W := (volume { y : s3_V d | ∑ k, y k ^ 2 < 1 }).toReal + 1
 have hW : 0 < W := by positivity
 set b := (d : ℝ) - p; have hb : 0 < b := sub_pos.mpr hp; set q := (2 : ℝ) ^ (-b)
 have q1 : q < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hb)
 let I : ℝ → ℝ := fun r => ∫ y in { y : s3_V d | ∑ k, y k ^ 2 < r ^ 2 }, (1 + ∑ k, y k ^ 2) ^ (-(p
   / 2))
 refine ⟨W + W * (2 : ℝ) ^ p / (1 - q), add_pos hW (div_pos (by positivity) (sub_pos.mpr q1)),
   fun R hR => ?_⟩
 have R0 : 0 < R := one_pos.trans_le hR
 have hi : ∀ k : ℕ, I R ≤ I (R / 2 ^ k) + W * (2 : ℝ) ^ p * R ^ b * ∑ j ∈ range k, q ^ j := fun k
   => by
   induction k with
   | zero => simp only [pow_zero, div_one, Finset.range_zero, Finset.sum_empty, mul_zero,
     add_zero]; exact le_rfl
   | succ k ih =>
     have hs : I (R / 2 ^ k) ≤ I (R / 2 ^ k / 2) + W * (2 : ℝ) ^ p * (R / 2 ^ k) ^ b := s3_bf hp0
       (by positivity)
     rw [div_div, ← pow_succ, show (R / 2 ^ k) ^ b = R ^ b * q ^ k by
       rw [div_rpow R0.le (by positivity), ← s3_rc 2 k, ← rpow_mul zero_le_two,
         div_eq_mul_inv, ← rpow_neg zero_le_two, show -((k : ℝ) * b) = -b * k by ring,
         rpow_mul zero_le_two, s3_rc]] at hs
     rw [sum_range_succ, mul_add]; linarith
 set n := Nat.ceil R; set rn := R / 2 ^ n; have rp : 0 < rn := by positivity
 have r1 : rn ≤ 1 := (div_le_one (by positivity)).mpr ((Nat.le_ceil R).trans
   (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le))
 have ib : I rn ≤ W * R ^ b := (((setIntegral_mono_on (s3_r (half_pos hp0).le _)
   (integrableOn_const (s3_bt d _).ne) (s3_bm d _)
   fun y _ => rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (s3_f y))
     (by linarith)).trans_eq
       (by rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real,
     fin_ball_volume_toReal d rp])
   ).trans ((mul_le_of_le_one_left toReal_nonneg (pow_le_one₀ rp.le r1)).trans ((lt_add_one
     _).le))).trans
   (le_mul_of_one_le_right hW.le (one_le_rpow hR hb.le))
 have gm : ∑ j ∈ range n, q ^ j ≤ (1 - q)⁻¹ := by
   rw [geom_sum_eq q1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, inv_eq_one_div]
   exact s3_dv (sub_le_self 1 (by positivity)) (sub_pos.mpr q1).le
 exact ((hi n).trans (add_le_add ib (s3_ml gm (by positivity)))).trans_eq (by ring)
private lemma sphere_rescale_ball_integral {d : ℕ} (_hd : 1 ≤ d) {a r : ℝ} (ha : 0 < a)
    (_hr : 0 < r) {φ : ℝ → ℝ} (_hφ_c : Continuous φ) (_hφ_nn : ∀ s, 0 ≤ φ s) :
    (∫ u : Fin d → ℝ in { u | ∑ k : Fin d, u k ^ 2 < r ^ 2 }, φ (a ^ 2 * ∑ k : Fin d, u k ^ 2)) =
      a ^ (-(d : ℝ)) * ∫ y : Fin d → ℝ in { y | ∑ k : Fin d, y k ^ 2 < (a * r) ^ 2 },
        φ (∑ k : Fin d, y k ^ 2) := by
 have h0 : (fun y : s3_V d => a⁻¹ • y) '' { y | ∑ k, y k ^ 2 < (a * r) ^ 2 } = { u | ∑ k, u k ^ 2 <
     r ^ 2 } := Set.ext fun u =>
   ⟨by
     rintro ⟨y, hy, rfl⟩; simp only [Set.mem_ofPred] at hy ⊢
     simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, inv_pow]
     rwa [inv_mul_lt_iff₀ (pow_pos ha 2), ← mul_pow],
    fun hu => ⟨a • u, by
      simp only [Set.mem_ofPred] at hu ⊢; simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ←
        mul_sum]
      nlinarith [pow_pos ha 2], inv_smul_smul₀ ha.ne' u⟩⟩
 rw [← h0, integral_image_eq_integral_abs_det_fderiv_smul volume (s3_bm d _) (fun y _
   => (show HasFDerivAt (fun z : s3_V d => a⁻¹ • z) _ y from (hasFDerivAt_id y).const_smul
     a⁻¹).hasFDerivWithinAt) fun _ _ _ _ h => by
     simpa [ha.ne'] using h]
 simp_rw [show |(a⁻¹ • ContinuousLinearMap.id ℝ (s3_V d)).det| = a ^ (-(d : ℝ)) by
   change |LinearMap.det (a⁻¹ • LinearMap.id)| = _
   rw [LinearMap.det_smul, Module.finrank_fin_fun, det_id, mul_one, abs_pow, abs_of_pos
     (inv_pos.mpr ha), inv_pow, ← s3_rc, ← rpow_neg ha.le], smul_eq_mul]
 rw [integral_const_mul]; congr 1
 exact setIntegral_congr_fun (s3_bm d _) fun _ _ => by
   simp [Pi.smul_apply, mul_pow, ← mul_sum, inv_pow, (pow_pos ha 2).ne']
private noncomputable def s3_bg {d : ℕ} (H : s3_V d → s3_V d) (x : s3_S d) : s3_S d := @dite _ (x.1
 0 = 1) (s3_cp _) (fun _ => s3_3 d) (fun _ => southPt (H (rawSouth x)))
private noncomputable def s3_bh {d : ℕ} (H : s3_V d → s3_V d) (w : s3_V d) : s3_V d := @ite _ (w =
 0) (s3_cp _) 0 (s3_I (H (s3_I w)))
private lemma s3_bi {d : ℕ} (hd : 1 ≤ d) {H : s3_V d → s3_V d} (Hs : ContDiff ℝ s3_7 H) (Hd : ∀ u, 0
   < (s3_8 H u).det)
   (Ho : ∀ u, 1 ≤ ∑ k, u k ^ 2 → H u = u) (Hz : ∀ u, H u = 0 ↔ u = 0) :
   Continuous (s3_bg H) ∧ (∀ u, s3_bg H (southPt u) = southPt (H u)) ∧
   (∀ w, s3_bg H (s3_W w) = s3_W (s3_bh H w)) ∧
   ContDiff ℝ s3_7 (s3_bh H) ∧
   (∀ w, 0 < (s3_8 (s3_bh H) w).det) ∧
   (∀ w, ∑ k, w k ^ 2 ≤ 1 → s3_bh H w = w) := by
 have hS : ∀ u, s3_bg H (southPt u) = southPt (H u) := fun u => by
   simp [s3_bg, dif_neg (s3_rs u).1, (s3_rs u).2]
 have cI : ∀ w, ∑ k, w k ^ 2 ≤ 1 → s3_bh H w = w := fun w hw =>
   if h0 : w = 0 then by simp [s3_bh, h0]
   else let hp := s3_rp hd h0; by simp [s3_bh, if_neg h0,
     Ho _ (hp.1.symm ▸ one_le_inv_iff₀.mpr ⟨s3_np h0, hw⟩), hp.2.2.1]
 have hN : ∀ w, s3_bg H (s3_W w) = s3_W (s3_bh H w) := fun w => by
   by_cases h0 : w = 0; · simp [h0, s3_bg, s3_ac, northPole, s3_bh]
   have hp := s3_rp hd h0
   have n1 : (s3_W w).1 0 ≠ 1 := fun h1 => h0 (by
     have := congrArg rawNorth ((s3_un _).mpr h1)
     rw [(s3_rn w).2] at this; rw [this]; ext; simp [rawNorth, northPole, succ_ne_zero])
   simp only [s3_bg, dif_neg n1, s3_bh, if_neg h0, hp.2.2.2.2.1, (s3_rp hd fun z
     => hp.2.1 ((Hz _).mp z)).2.2.2.2.2.1]
 have cS : ContDiff ℝ s3_7 (s3_bh H) := contDiff_iff_contDiffAt.mpr fun w =>
   if hl : ∑ k, w k ^ 2 < 1 then contDiffAt_id.congr_of_eventuallyEq (s3_em ((s3_i 1).mem_nhds hl)
     fun _ (hz : _ < 1) => cI _ hz.le)
   else let w0 : w ≠ 0 := fun h => hl (by norm_num [h]); let p1 := s3_rp hd w0
     ((s3_am hd fun z => p1.2.1 ((Hz _).mp z)).2.1.comp w (Hs.contDiffAt.comp w (s3_am hd
       w0).2.1)).congr_of_eventuallyEq
       (show s3_bh H =ᶠ[nhds w] s3_I ∘ H ∘ s3_I from s3_em (isOpen_ne.mem_nhds w0) fun _ hz
         => if_neg hz)
 have cD : ∀ w, 0 < (s3_J (fderiv ℝ (s3_bh H) w)).det := fun w => by
   by_cases hl : ∑ k, w k ^ 2 < 1
   · rw [(show s3_bh H =ᶠ[nhds w] id from s3_em ((s3_i 1).mem_nhds hl) fun _ (hz : _ < 1) => cI _
     hz.le).fderiv_eq, fderiv_id]; simp
   · have hw : w ≠ 0 := fun h => hl (by simp [h])
     have p1 := s3_rp hd hw; rw [(((s3_am hd fun z => p1.2.1 ((Hz _).mp z)).2.2.comp w
       ((Hs.differentiable (by simp) _).hasFDerivAt.comp w
       (s3_am hd hw).2.2)).congr_of_eventuallyEq (show s3_bh H =ᶠ[nhds w] s3_I ∘ H ∘ s3_I from
         s3_em (isOpen_ne.mem_nhds hw) fun _ hz => if_neg hz)).fderiv]
     change 0 < (toMatrix' (LinearMap.comp _ (LinearMap.comp _ _))).det
     simp only [toMatrix'_comp, s3_ct, s3_tl, det_mul]
     exact mul_pos (s3_am hd fun z => p1.2.1 ((Hz _).mp z)).1 (mul_pos (Hd _) (s3_am hd hw).1)
 refine ⟨continuous_iff_continuousAt.mpr fun x => ?_, hS, hN, cS, cD, cI⟩
 by_cases hx : x.1 0 = 1
 · exact ((s3_w d).continuousAt.comp (cS.continuous.continuousAt.comp (s3_aa (by linarith)))).congr
     (s3_em
     (s3_o0.mem_nhds (show x.1 0 ≠ -1 by linarith)) fun _ (hy : _ ≠ -1) =>
       (hN _).symm.trans (congrArg _ (s3_y hy)))
 · exact ((s3_v d).continuousAt.comp (Hs.continuous.continuousAt.comp (s3_z hx))).congr (s3_em
     (s3_o0.mem_nhds hx)
     fun _ (hy : _ ≠ 1) => (dif_neg hy : s3_bg H _ = _).symm)
private lemma s3_bj {d : ℕ} (gM : s3_O d) (ha : s3_A d gM) : gM.vol Set.univ < ⊤ := by
 have fh : ∀ (K : Set (s3_S d)) e, IsClosed K → e ∈ gM.charts → K ⊆ e.source →
     gM.vol K < ⊤ := fun K e Kc he sb => by
   rw [gM.vol_chart e he K Kc.measurableSet sb]
   by_cases ne : K.Nonempty
   · have cp : IsCompact ((fun y => (e y).1) '' K) := Kc.isCompact.image_of_continuousOn
       (continuous_subtype_val.comp_continuousOn (e.continuousOn_toFun.mono sb))
     have mc : ContinuousOn (fun v => (gM.metric e v).det) (Subtype.val '' e.target) :=
       continuousOn_iff_continuous_domRestrict.mpr (Continuous.matrix_det (s3_cm fun i j
         => continuousOn_iff_continuous_domRestrict.mp (gM.metric_smooth e he i j).continuousOn))
     obtain ⟨_, -, hm⟩ := cp.exists_isMaxOn (ne.image _) ((continuous_sqrt.comp_continuousOn
       mc).mono fun _ ⟨y, hy, h⟩ =>
         h ▸ ⟨e y, s3_9 e (sb hy), rfl⟩)
     exact (setLIntegral_mono' cp.isClosed.measurableSet fun _ hv =>
       ofReal_le_ofReal (hm hv)).trans_lt
       (by
         simp only [MeasureTheory.lintegral_const, Measure.restrict_apply, MeasurableSet.univ,
           Set.univ_inter]
         exact mul_lt_top ofReal_lt_top cp.measure_lt_top)
   · simp [not_nonempty_iff_eq_empty.mp ne]
 rw [show (Set.univ : Set (s3_S d)) = { x | x.1 0 ≤ 1 / 2 } ∪ { x | -(1 / 2 : ℝ) ≤ x.1 0 }
   from Set.ext fun x => ⟨fun _ => if h : x.1 0 ≤ 1 / 2 then Or.inl h else
     Or.inr (show -(1 / 2 : ℝ) ≤ x.1 0 by linarith), fun _ => trivial⟩]
 exact (measure_union_le _ _).trans_lt (add_lt_top.mpr ⟨fh _ (s3_U d) (isClosed_le (s3_x 0) s3_cc)
      (ha ▸ Or.inl rfl) fun x (h : x.1 0 ≤ 1 / 2) (e : x.1 0 = 1) => by linarith,
    fh _ (s3_N d) (isClosed_le s3_cc (s3_x 0)) (ha ▸ Or.inr rfl) fun x (h : -(1 / 2) ≤ x.1 0) (e :
      x.1 0 = -1) => by linarith⟩)
private lemma s3_bk {d : ℕ} (hd : 2 ≤ d) (gM : s3_O d) (ha : s3_A d gM) {F G : s3_V d → s3_V d} (Fs
   : ContDiff ℝ s3_7 F) (Gs : ContDiff ℝ s3_7 G)
   (hl : LeftInverse G F) (hr : RightInverse G F) (F0 : F 0 = 0)
   (Fd : ∀ u, 0 < (s3_8 F u).det)
   (Gd : ∀ u, 0 < (s3_8 G u).det)
   (Fo : ∀ u, 1 ≤ ∑ k, u k ^ 2 → F u = u ∧ G u = u) :
   let h := s3_bg F
   IsSmoothOrientedDiffeo gM gM h ∧ h (southPole d) = southPole d ∧
   h (s3_3 d) = s3_3 d ∧ (∀ l : ℝ, 0 < l → IsSmoothOrientedDiffeo gM (s3_R d hd) (s3_D d l ∘ h)) ∧
   (∀ {l : ℝ}, 0 < l → ∀ u, s3_Y gM (s3_R d hd) (s3_D d l ∘ h) (southPt u) = (2 * l / (1 + l ^ 2 *
       ∑ k, F u k ^ 2)) * s3_1 (s3_ba gM (s3_U d) u) 1 (s3_8 F u)) ∧
   (∀ {l : ℝ}, 0 < l → ∀ w, ∑ k, w k ^ 2 < 1 → s3_Y gM (s3_R d hd) (s3_D d l ∘ h) (s3_W w) = (2 *
       l⁻¹ / (1 + ∑ k, (l⁻¹ • w) k ^ 2)) * s3_1 (s3_ba gM (s3_N d) w) 1 1) ∧
   (∀ {l : ℝ}, 0 < l → Continuous (s3_Y gM (s3_R d hd) (s3_D d l ∘ h))) := by
 intro h; have d1 : 1 ≤ d := by omega
 have G0 : G 0 = 0 := by simpa [F0] using hl 0
 have pF := s3_bi d1 Fs Fd (fun u x => (Fo u x).1) fun u
   => ⟨fun x => by simpa [x, G0] using (hl u).symm, fun x => x ▸ F0⟩
 have pI := s3_bi d1 Gs Gd (fun u x => (Fo u x).2) fun u
   => ⟨fun x => by simpa [x, F0] using (hr u).symm, fun x => x ▸ G0⟩
 have li : ∀ {A B : s3_V d → s3_V d}, LeftInverse A B → LeftInverse (s3_bg A) (s3_bg B) := fun H x
     =>
   if hx : x.1 0 = 1 then by
     rw [(s3_un x).mpr hx]; simp [s3_bg, northPole]
   else by rw [← s3_sr hx]; simp [s3_bg, (s3_rs _).1,
     (s3_rs _).2, H _]
 have fm : ∀ {H : s3_V d → s3_V d}, ContDiff ℝ s3_7 H → ∀ (a : ℝ) z, s3_8 (fun x => a • H x) z =
       a • s3_J (fderiv ℝ H z) := fun {H} Hs a z => by
   dsimp only [s3_8]; rw [show (fun x => a • H x) = a • H from funext fun _ => (Pi.smul_apply _ _
     _).symm,
     ((Hs.differentiable (by simp) z).hasFDerivAt.const_smul a).fderiv]; rfl
 have sp : ∀ {l : ℝ}, 0 < l → s3_bb gM (s3_R d hd) (s3_D d l ∘ h) (fun u
     => l • F u) (fun w => l⁻¹ • s3_bh F w) := fun {l} l0 =>
   let mc := s3_mc (d := d) l0
   s3_bc d1 ha (rfl : s3_A d (s3_R d hd)) (mc.1.comp pF.1) (fun u
     => by dsimp [h]; rw [pF.2.1, mc.2.2.2.2.2.1])
     (fun w => by dsimp [h]; rw [pF.2.2.1, mc.2.2.2.2.2.2.1])
     (Fs.const_smul _) (pF.2.2.2.1.const_smul _)
     (fun u => by
       rw [fm Fs, Matrix.det_smul, Fintype.card_fin]; exact mul_pos (pow_pos l0 d) (Fd u))
     (fun w => by rw [fm pF.2.2.2.1, Matrix.det_smul, Fintype.card_fin]
                  exact mul_pos (pow_pos (inv_pos.mpr l0) d) (pF.2.2.2.2.1 w))
 have GS := rawMetric_props d1 gM ha (s3_U d) (by rw [ha]; exact Or.inl rfl)
 have GN := rawMetric_props d1 gM ha (s3_N d) (by rw [ha]; exact Or.inr rfl)
 have sc : ∀ {M : s3_M d}, M.PosDef → ∀ {b : ℝ}, 0 < b → ∀ v A, s3_1 M (roundRawMetric d v) (b • A)
     = (2 * b / (1 + ∑ k, v k ^ 2)) * s3_1 M 1 A :=
   fun {M} hM {b} hb v A => by
     set c := 2 / (1 + ∑ k, v k ^ 2)
     have hs := s3_c d1 hM PosDef.one (a := 1) one_pos (div_pos zero_lt_two (s3_g v)) (b • A)
     simp only [one_pow, one_smul, div_one] at hs
     rw [show roundRawMetric d v = (c ^ 2) • 1 by simp only [roundRawMetric, c, div_pow]; norm_num,
       hs, s3_b d1 hM PosDef.one hb, ← mul_assoc]; congr 1; ring
 have dS : ∀ {l : ℝ}, 0 < l → ∀ u, s3_Y gM (s3_R d hd) (s3_D d l ∘ h) (southPt u) = (2 * l / (1 + l
       ^ 2 * ∑ k, F u k ^ 2)) * s3_1 (s3_ba gM (s3_U d) u) 1 (s3_8 F u) := fun {l} l0 u => by
   rw [(sp l0).2.1 u, show s3_ba _ _ _ = _ from (roundSphere_rawMetric_eq hd _).1, fm Fs, sc (GS.1
     u) l0]
   simp [Pi.smul_apply, mul_pow, ← mul_sum]
 have dN : ∀ {l : ℝ}, 0 < l → ∀ w, ∑ k, w k ^ 2 < 1 → s3_Y gM (s3_R d hd) (s3_D d l ∘ h) (s3_W w) =
       (2 * l⁻¹ / (1 + ∑ k, (l⁻¹ • w) k ^ 2)) * s3_1 (s3_ba gM (s3_N d) w) 1 1 :=
   fun {l} l0 w hw => by
     have fw : s3_J (fderiv ℝ (fun z => l⁻¹ • s3_bh F z) w) = l⁻¹ • 1 := by
       rw [← s3_q l⁻¹ w]; dsimp only [s3_8]; congr 1; exact EventuallyEq.fderiv_eq (s3_em ((s3_i
         1).mem_nhds hw) fun _ (hz : _ < 1) => congrArg (l⁻¹ • ·) (pF.2.2.2.2.2 _ hz.le))
     rw [(sp l0).2.2 w]; dsimp only [s3_8]; rw [show s3_ba _ _ _ = _ from (roundSphere_rawMetric_eq
       hd _).2, pF.2.2.2.2.2 w hw.le, fw,
       sc (GN.1 w) (inv_pos.mpr l0)]
 refine ⟨⟨s3_bg G, li hl, li hr, (s3_bc d1 ha ha pF.1 pF.2.1 pF.2.2.1 Fs pF.2.2.2.1 Fd
       pF.2.2.2.2.1).1,
     (s3_bc d1 ha ha pI.1 pI.2.1 pI.2.2.1 Gs pI.2.2.2.1 Gd pI.2.2.2.2.1).1⟩,
   by dsimp [h]; rw [← southPt_zero, pF.2.1, F0, southPt_zero],
   by simp [h, s3_bg, northPole], fun l l0 => ?_, dS, dN,
   fun {l} l0 => continuous_iff_continuousAt.mpr fun x => ?_⟩
 · have mc := s3_mc (d := d) l0; have mi := s3_mc (d := d) (inv_pos.mpr l0)
   have cd : ∀ {H : s3_V d → s3_V d}, ContDiff ℝ s3_7 H → (∀ z, 0 < (s3_8 H z).det) → ∀ {a : ℝ}, 0
       < a → ∀ z,
       0 < (s3_J (fderiv ℝ (fun v => H (a • v)) z)).det :=
     fun {H} Hs Hd {a} a0 z => by
       rw [(show HasFDerivAt (fun v => H (a • v)) _ z from HasFDerivAt.comp (g := H) z
         (Hs.differentiable (by simp) _).hasFDerivAt ((hasFDerivAt_id z).const_smul a)).fderiv]
       change 0 < (toMatrix' (LinearMap.comp _ _)).det
       rw [toMatrix'_comp, det_mul, ← (show HasFDerivAt (fun v : s3_V d => a • v) _ z
         from (hasFDerivAt_id z).const_smul a).fderiv, show toMatrix' _ = _ from s3_q a z]
       rw [Matrix.det_smul, Fintype.card_fin, det_one, mul_one]
       exact mul_pos (Hd _) (pow_pos a0 d)
   exact ⟨s3_bg G ∘ s3_D d l⁻¹, fun x
     => by dsimp [s3_D]; rw [mi.2.1 l l0, inv_mul_cancel₀ l0.ne', mc.2.2.1]; exact li hl x,
     fun y => by
       dsimp [h, s3_D]; rw [li hr, mc.2.1 l⁻¹ (inv_pos.mpr l0), mul_inv_cancel₀ l0.ne', mc.2.2.1];
         rfl,
     (sp l0).1, (s3_bc d1 (rfl : s3_A d (s3_R d hd)) ha (pI.1.comp mi.1) (fun u
       => by dsimp; rw [mi.2.2.2.2.2.1, pI.2.1])
       (fun w => by dsimp; rw [mi.2.2.2.2.2.2.1, inv_inv, pI.2.2.1])
       (Gs.comp (contDiff_id.const_smul _)) (pI.2.2.2.1.comp (contDiff_id.const_smul _))
       (cd Gs Gd (inv_pos.mpr l0)) (cd pI.2.2.2.1 pI.2.2.2.2.1 l0)).1⟩
 · by_cases hx : x.1 0 = 1
   · have rn := s3_aa (x := x) (by linarith)
     exact (((Continuous.div s3_cc (by fun_prop) fun _ => (s3_g _).ne').mul
       (continuous_distToCO_metric d1 GN.1 (fun _ => PosDef.one) (s3_cm fun i j
         => (GN.2.1 i j).continuous) s3_cc
         s3_cc)).continuousAt.comp rn).congr (s3_em
       (inter_mem (s3_o0.mem_nhds (show x.1 0 ≠ -1 by linarith)) (((s3_h d).continuousAt.comp
         rn).tendsto (Iio_mem_nhds (by
           change ∑ k, rawNorth x k ^ 2 < 1; rw [(s3_un x).mpr hx]
           simp [rawNorth, northPole, succ_ne_zero]))))
       fun _ ⟨hy, h1⟩ => (dN l0 _ h1).symm.trans (congrArg _ (s3_y hy)))
   · exact (((Continuous.div s3_cc (s3_cc.add (s3_cc.mul ((s3_h d).comp Fs.continuous))) fun u
         => by dsimp; positivity).mul
         (continuous_distToCO_metric d1 GS.1 (fun _ => PosDef.one) (s3_cm fun i j
           => (GS.2.1 i j).continuous) s3_cc
           (s3_m Fs))).continuousAt.comp (s3_z hx)).congr
       (s3_em ((isOpen_ne_fun ((s3_ca 0).comp continuous_subtype_val) s3_cc).mem_nhds hx) fun _ (hy
         : _ ≠ 1) => (dS l0 _).symm.trans (congrArg _ (s3_sr hy)))
private lemma s3_bl {d : ℕ} (hd : 2 ≤ d) (gM : s3_O d) (hn : s3_A d gM) : ∃ (J : s3_S d → s3_S d) (c
   : ℝ), 0 < c ∧ IsSmoothOrientedDiffeo gM gM J ∧ J (southPole d) = southPole d ∧ J (s3_3 d) = s3_3
     d ∧ (∀ l : ℝ, 0 < l → IsSmoothOrientedDiffeo gM (s3_R d hd) (s3_D d l ∘ J)) ∧
     (∀ {p : ℝ}, 0 < p → ∃ B : ℝ, 0 < B ∧ ∀ l : ℝ, 2 ≤ l → conformalEnergy gM (s3_R d hd) p (s3_D d
       l ∘ J) ≤ B * (l ^ (-(d : ℝ)) * (∫ y : s3_V d in { y | ∑ k, y k ^ 2 < (c * l) ^ 2 }, (1 + ∑
           k, y k ^ 2) ^ (-(p / 2))) + l ^ (-p))) := by
 have hs : 1 ≤ d := by omega
 let GS := s3_ba gM (s3_U d); have hf := rawMetric_props hs gM hn _ (by rw [hn]; exact Or.inl rfl)
 have he := rawMetric_props hs gM hn _ (by rw [hn]; exact Or.inr rfl)
 obtain ⟨F, G, r0, m, q3, q4, hm, hc, hj, hl, hr, h6, h8, hh, h9, hb, h7⟩ := s3_be hs (hf.1 0)
 obtain ⟨qe, qd, qc, ho, hx, ht, h3⟩ := s3_bk hd gM hn hc hj hl hr h6 h8 hh hb; let J := s3_bg F
 obtain ⟨r1, C, q5, -, hC, h0⟩ := distToCO_lipschitz_at_whitened hs hf.1 hf.2.1
 set r := min r0 r1; have q7 : 0 < r := lt_min q3 q5
 have q6 : r < 1 := (min_le_left _ _).trans_lt q4
 set A := 2 * C / m; have hA : 0 < A := by positivity
 have q0 : ∀ {l : ℝ}, 0 < l → ∀ u, ∑ k, u k ^ 2 < r ^ 2 → s3_Y gM (s3_R d hd) (s3_D d l ∘ J)
     (southPt u) ≤ A * (1 + (m * l) ^ 2 * ∑ k, u k ^ 2) ^ (-(1 / 2 : ℝ)) := fun {l} l0 u hu => by
   rw [hx l0 u, show s3_8 F u = s3_0 (hf.1 0) (1 / 2) by
     dsimp only [s3_8]
     rw [(((s3_4 (s3_0 (hf.1 0) (1 / 2))).hasFDerivAt).congr_of_eventuallyEq (s3_em ((s3_i
       _).mem_nhds (hu.trans_le (by nlinarith [min_le_left r0 r1]))) fun _ (z : _ < _)
         => h9 _ z.le)
       ).fderiv]; exact s3_tl _]
   set s := ∑ k, u k ^ 2; set D := 1 + (m * l) ^ 2 * s; have hD : 0 < D := by positivity
   have h2 : m * l * √s ≤ D ^ (1 / 2 : ℝ) := by
     rw [← sqrt_eq_rpow, ← sqrt_sq (mul_pos hm l0).le, ← sqrt_mul (sq_nonneg _)]
     exact sqrt_le_sqrt (by linarith)
   refine (mul_le_mul (div_le_div_of_nonneg_left (by positivity) hD
       (by linarith [s3_ml (h7 u) (sq_nonneg l)]))
     (h0 u (hu.le.trans (by nlinarith [min_le_right r0 r1])))
     (s3_a hs (hf.1 u) PosDef.one _) (by positivity)).trans ?_
   rw [show 2 * l / D * (C * √s) = A * (m * l * √s / D) by
     dsimp [A]; have := hm.ne'; field_simp]
   exact (s3_ml (s3_dv h2 hD.le) hA.le).trans_eq
     (by congr 1; rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hD]; norm_num)
 obtain ⟨M1, _, q8⟩ := s3_l (continuous_distToCO_metric hs hf.1 (fun _
   => PosDef.one) (s3_cm fun i j => (hf.2.1 i j).continuous)
   s3_cc (s3_m hc))
 obtain ⟨M2, hk, q9⟩ := s3_l (continuous_distToCO_metric hs he.1 (fun _
   => PosDef.one) (s3_cm fun i j => (he.2.1 i j).continuous)
   s3_cc s3_cc)
 set K := max (2 * M1 / (m ^ 2 * r ^ 2)) (2 * M2); have hK : 0 < K := lt_max_of_lt_right (by
   positivity)
 have q1 : ∀ {l : ℝ}, 0 < l → ∀ u, r ^ 2 ≤ ∑ k, u k ^ 2 → s3_Y gM (s3_R d hd) (s3_D d l ∘ J)
     (southPt u) ≤ K * l⁻¹ := fun {l} l0 u hu =>
   if hle : ∑ k, u k ^ 2 ≤ 1 then by
     rw [hx l0 u]
     have h1 : l ^ 2 * (m ^ 2 * r ^ 2) ≤ 1 + l ^ 2 * ∑ k, F u k ^ 2 := by
       linarith [s3_ml ((s3_ml hu (sq_nonneg m)).trans (h7 u)) (sq_nonneg l)]
     exact (mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) h1) (q8 u hle)
       (s3_a hs (hf.1 u) PosDef.one _) (by positivity)).trans
       ((le_of_eq (by have := l0.ne'; have := hm.ne'; have := q7.ne'; field_simp)).trans (s3_mr
         (le_max_left _ _) (inv_nonneg.mpr l0.le)))
   else by
     have hp := s3_rp hs fun (h : u = 0) => hle (by norm_num [h])
     have hw : ∑ k, s3_I u k ^ 2 < 1 := hp.1.symm ▸ inv_lt_one_of_one_lt₀ (lt_of_not_ge hle)
     rw [← hp.2.2.2.2.2.1, ht l0 _ hw, mul_comm K]
     exact (mul_le_mul (div_le_self (by positivity) (le_add_of_nonneg_right (sum_nonneg fun _ _ =>
       sq_nonneg _))) (q9 _ hw.le)
       (s3_a hs (he.1 _) PosDef.one 1) (by positivity)).trans
       (by rw [mul_assoc, mul_left_comm]; exact s3_ml (le_max_right _ _) (by positivity))
 have hy : Continuous fun u => √((GS u).det) := continuous_sqrt.comp (Continuous.matrix_det (s3_cm
   fun i j => (hf.2.1 i j).continuous))
 obtain ⟨D0, h5, qa⟩ := s3_l hy; have : IsFiniteMeasure gM.vol := ⟨s3_bj gM hn⟩
 have hv : gM.vol = s3_mkSphereVol GS := s3_az hs gM hn
 have q2 : ∀ {g : s3_S d → ℝ}, Continuous g → Integrable (fun u
     => g (southPt u) * √((GS u).det)) := fun {g} hg => by
   have hi := hg.integrable_of_hasCompactSupport (μ := gM.vol) (HasCompactSupport.of_compactSpace
     _)
   have hm := hg.aestronglyMeasurable (μ := gM.vol); rw [hv] at hi hm; unfold s3_mkSphereVol at hi;
     unfold s3_mkSphereVol at hm
   rw [integrable_map_measure hm (s3_v d).aemeasurable, integrable_withDensity_iff
     hy.measurable.ennreal_ofReal (of_forall fun _ => ofReal_lt_top)] at hi
   exact hi.congr (of_forall fun _ => by simp [toReal_ofReal (sqrt_nonneg _)])
 have hz : Integrable fun u => √((GS u).det) := by
   simpa using q2 (s3_cc : Continuous fun _ : s3_S d => (1 : ℝ))
 have qb : (∫ u, √((GS u).det)) = gM.vol.real Set.univ := by
   refine (integral_congr_ae (of_forall fun u => ?_)).trans ((sphere_integral_eq_rawSouth hs gM hn
     (φ := fun _ => (1 : ℝ)) aestronglyMeasurable_const).symm.trans (by simp))
   simp [GS, s3_ba, det_mul, det_transpose]
 refine ⟨J, m * r, mul_pos hm q7, qe, qd, qc, ho, fun {p} hp =>
   ⟨max (D0 * A ^ p * m ^ (-(d : ℝ))) ((gM.vol.real Set.univ + 1) * K ^ p), lt_max_of_lt_right
     (mul_pos (by positivity) (by positivity)), fun l h4 => ?_⟩⟩
 have l0 : 0 < l := by linarith
 set a := m * l; have ha : 0 < a := mul_pos hm l0
 have pc : Continuous fun x =>
     s3_Y gM (s3_R d hd) (s3_D d l ∘ J) x ^ p :=
   (h3 l0).rpow_const fun _ => Or.inr hp.le
 have ia := q2 pc; have Bm := s3_bm d (r ^ 2)
 have nn : ∀ u, 0 ≤ s3_Y gM (s3_R d hd) (s3_D d l ∘ J) (southPt u) := fun u
   => (hx l0 u).symm ▸ mul_nonneg (by positivity) (s3_a hs (hf.1 u) PosDef.one _)
 unfold conformalEnergy; rw [sphere_integral_eq_rawSouth hs gM hn pc.aestronglyMeasurable]
 change (∫ u, _ ^ p * √((GS u).det)) ≤ _
 rw [← integral_add_compl Bm ia, mul_add]; refine add_le_add ?_ ?_
 · let g : ℝ → ℝ := fun s => (1 + |s|) ^ (-(p / 2))
   have gc : Continuous g := Continuous.rpow_const (by fun_prop) fun _ => Or.inl (by positivity)
   have mi : IntegrableOn (fun u : s3_V d => g (a ^ 2 * ∑ k, u k ^ 2)) { u | ∑ k, u k ^ 2 < r ^ 2 }
       := IntegrableOn.of_bound (s3_bt d _)
     (gc.comp (by fun_prop)).aestronglyMeasurable 1 (of_forall fun _ => by
       rw [norm_of_nonneg (by positivity)]
       exact rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (abs_nonneg _)) (by linarith))
   refine ((setIntegral_mono_on ia.integrableOn (mi.const_mul (D0 * A ^ p)) Bm fun u (hu : ∑ k, u k
     ^ 2 < r ^ 2) => ?_).trans_eq ?_).trans (s3_mr (le_max_left _ _) (mul_nonneg (by positivity)
       (setIntegral_nonneg (s3_bm d _) fun _ _ => by positivity)))
   · dsimp [g]; rw [abs_of_nonneg (by positivity), mul_assoc D0, mul_comm D0]
     exact mul_le_mul ((rpow_le_rpow (nn u) (q0 l0 u hu) hp.le).trans_eq (by
         rw [mul_rpow hA.le (by positivity), ← rpow_mul (by positivity)]; congr 2; ring))
       (qa u (hu.le.trans (by nlinarith))) (sqrt_nonneg _) (by positivity)
   · rw [integral_const_mul, sphere_rescale_ball_integral hs ha q7 gc fun _ => by
         positivity, show a ^ (-(d : ℝ)) = m ^ (-(d : ℝ)) * l ^ (-(d : ℝ)) from mul_rpow hm.le
           l0.le, show a * r = m * r * l by simp only [a]; ring,
       show (∫ y : s3_V d in { y : s3_V d | ∑ k, y k ^ 2 < (m * r * l) ^ 2 }, g (∑ k, y k ^ 2)) =
         ∫ y : s3_V d in { y : s3_V d | ∑ k, y k ^ 2 < (m * r * l) ^ 2 }, (1 + ∑ k, y k ^ 2) ^ (-(p
           / 2)) from
         setIntegral_congr_fun (s3_bm d _) fun y _ => by
           dsimp only [g]; rw [abs_of_nonneg (s3_f y)]]
     simp only [mul_assoc]
 · set q := K ^ p * l ^ (-p); have hq : 0 ≤ q := by positivity
   refine ((setIntegral_mono_on ia.integrableOn (hz.const_mul q).integrableOn Bm.compl fun u hu
     => s3_mr ((rpow_le_rpow (nn u) (q1 l0 u (le_of_not_gt hu)) hp.le).trans_eq
         (by rw [mul_rpow hK.le (by positivity), inv_rpow l0.le, ← rpow_neg l0.le]))
       (sqrt_nonneg _)).trans (setIntegral_le_integral (hz.const_mul q) (of_forall fun _
         => by positivity))).trans ?_
   rw [integral_const_mul, qb, mul_comm q]
   exact (s3_mr ((lt_add_one _).le) hq).trans ((s3_mr (le_max_right _ _) (by positivity)).trans_eq'
     (by simp only [q]; ring))
private theorem s3_univ_decay_p {d : ℕ} (hd : 2 ≤ d)
    (gM : OrientedRiemannianStructure d (UnitSphere d)) (hatlas : s3_hasStereo d gM) :
    IsClosedManifold gM ∧
    ∃ Φ : UnitSphere d → UnitSphere d,
      IsSmoothOrientedDiffeo gM gM Φ ∧
      Φ (southPole d) = southPole d ∧
      Φ (northPole d) = northPole d ∧
      (∀ lam : ℝ, 0 < lam →
        IsSmoothOrientedDiffeo gM (roundSphere d hd) (mobiusDilation d lam ∘ Φ)) ∧
      (∀ p : ℝ, (d : ℝ) < p → ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 2 ≤ lam →
        conformalEnergy gM (roundSphere d hd) p (mobiusDilation d lam ∘ Φ) ≤
          C * lam ^ (-(d : ℝ))) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 2 ≤ lam →
        conformalEnergy gM (roundSphere d hd) (d : ℝ) (mobiusDilation d lam ∘ Φ) ≤
          C * (lam ^ (-(d : ℝ)) * Real.log lam)) ∧
      (∀ p : ℝ, 0 < p → p < (d : ℝ) → ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 2 ≤ lam →
        conformalEnergy gM (roundSphere d hd) p (mobiusDilation d lam ∘ Φ) ≤
          C * lam ^ (-p)) := by
 have h5 : 1 ≤ d := by omega
 have h6 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
 obtain ⟨Φ, c, hc, he, hb, h9, h4, h7⟩ := s3_bl hd gM hatlas
 have h3 : ∀ {q a b : ℝ}, 0 ≤ q → 0 ≤ a → a ≤ b → (∫ y : s3_V d in { y | ∑ k, y k ^ 2 < a ^ 2 }, (1
     + ∑ k, y k ^ 2) ^ (-q)) ≤
     ∫ y : s3_V d in { y | ∑ k, y k ^ 2 < b ^ 2 }, (1 + ∑ k, y k ^ 2) ^ (-q) :=
   fun {_ a _} hq ha hle => setIntegral_mono_set (s3_r hq _) (of_forall fun _ => by positivity)
     (of_forall fun _ (hy : _ < a ^ 2) => hy.trans_le (by nlinarith))
 refine ⟨s3_ay hatlas, Φ, he, hb, h9, h4, fun p hp => ?_, ?_, fun p h8 hp => ?_⟩
 · obtain ⟨B, hB, hm⟩ := h7 (h6.trans hp)
   obtain ⟨hi, -⟩ := (integral_one_add_norm_sq_rpow h5).1 (p / 2) (by linarith)
   set Ib := ∫ y : s3_V d, (1 + ∑ k, y k ^ 2) ^ (-(p / 2))
   have : 0 ≤ Ib := integral_nonneg fun _ => by positivity
   refine ⟨B * (Ib + 1), by positivity, fun l hl => (hm l hl).trans ?_⟩
   rw [mul_assoc, add_mul, one_mul]; refine s3_ml (add_le_add ?_ (rpow_le_rpow_of_exponent_le
     (by linarith) (by linarith))) hB.le
   rw [mul_comm Ib]; exact s3_ml (setIntegral_le_integral hi (of_forall fun _
     => by positivity)) (by positivity)
 · obtain ⟨B, hB, hm⟩ := h7 h6; set L := 2 * Real.pi ^ ((d : ℝ) / 2) / Gamma ((d : ℝ) / 2)
   have : 0 < L := div_pos (by positivity) (Gamma_pos_of_pos (half_pos h6))
   obtain ⟨R0, h0⟩ := tendsto_atTop.mp (s4a_0 h5) 1 one_pos
   set R1 := max 2 (max R0 (c + 1)); have : 2 ≤ R1 := le_max_left _ _
   have l2 : 0 < log 2 := log_pos one_lt_two
   have hq : 0 ≤ log R1 / log 2 := div_nonneg (log_nonneg (by linarith)) l2.le
   set K := (L + 1) * (1 + log R1 / log 2)
   refine ⟨B * (K + (log 2)⁻¹), by positivity, fun l hl => (hm l hl).trans ?_⟩
   have lg := log_le_log zero_lt_two hl; have Rl : 0 < log (R1 * l) := log_pos (by nlinarith)
   have dR := h0 (R1 * l) ((le_max_left _ _).trans ((le_max_right _ _).trans
     (le_mul_of_one_le_right (by linarith) (by linarith))))
   rw [dist_eq, abs_lt] at dR; have hI := s3_ml (sub_lt_iff_lt_add'.mp dR.2).le Rl.le
   rw [← mul_assoc, mul_inv_cancel₀ Rl.ne', one_mul, mul_comm (log _)] at hI
   have : c ≤ R1 := ((lt_add_one _).le).trans ((le_max_right _ _).trans (le_max_right _ _))
   have bi := ((h3 (half_pos h6).le (mul_nonneg hc.le (show 0 ≤ l by linarith)) (by
     nlinarith)).trans hI).trans
     (show (L + 1) * log (R1 * l) ≤ K * log l by
       rw [mul_assoc]; refine s3_ml ?_ (by positivity)
       rw [log_mul (by linarith) (by linarith), add_mul, one_mul, add_comm]
       exact add_le_add_right ((div_mul_cancel₀ _ l2.ne').symm.trans_le (s3_ml lg hq)) _)
   rw [mul_assoc, add_mul]; exact s3_ml (add_le_add ((s3_ml bi (by positivity)).trans_eq (by ring))
     ((le_mul_of_one_le_right (by positivity) ((one_le_div l2).mpr lg)).trans_eq
       (by rw [div_eq_mul_inv]; ring))) hB.le
 · obtain ⟨B, hB, hm⟩ := h7 h8
   obtain ⟨C, hC, hs⟩ := subcritical_ball_integral_le h5 h8 hp
   set R1 := max 1 c; have h1 : 0 < R1 := one_pos.trans_le (le_max_left _ _)
   refine ⟨B * (C * R1 ^ ((d : ℝ) - p) + 1), by positivity, fun l hl => (hm l hl).trans ?_⟩
   rw [mul_assoc, add_mul, one_mul]; refine s3_ml (add_le_add ?_ le_rfl) hB.le
   have h2 := ((h3 (half_pos h8).le (mul_nonneg hc.le (by linarith))
     (by nlinarith [le_max_right 1 c])).trans
     (hs (R1 * l) (by nlinarith [le_max_left 1 c]))).trans_eq
     (by rw [mul_rpow h1.le (by linarith)])
   refine (s3_ml h2 (by positivity : 0 ≤ l ^ (-(d : ℝ)))).trans_eq ?_
   rw [show l ^ (-(d : ℝ)) * (C * (R1 ^ ((d : ℝ) - p) * l ^ ((d : ℝ) - p))) = C * R1 ^ ((d : ℝ) -
     p) * (l ^ (-(d : ℝ)) * l ^ ((d : ℝ) - p)) by ring,
     ← Real.rpow_add (by linarith)]; congr 2; ring
private theorem s3_univ_inf_p {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p)
    (gM : OrientedRiemannianStructure d (UnitSphere d)) (hatlas : s3_hasStereo d gM) :
    (⨅ f : { f : UnitSphere d → UnitSphere d //
        IsSmoothOrientedDiffeo gM (roundSphere d hd) f },
      conformalEnergy gM (roundSphere d hd) p f.1) = 0 ∧
    (⨅ f : { f : UnitSphere d → UnitSphere d //
        IsSmoothImmersion gM (roundSphere d hd) f },
      conformalEnergy gM (roundSphere d hd) p f.1) = 0 := by
 have h5 : 1 ≤ d := by omega
 have h6 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
 obtain ⟨-, q, -, -, -, h1, h2, h3, h0⟩ := s3_univ_decay_p hd gM hatlas
 have h9 : ∀ g, 0 ≤ conformalEnergy gM (s3_R d hd) p g := fun g =>
   integral_nonneg fun x => rpow_nonneg (s3_a h5 (gM.metric_posDef _ (Classical.choose_spec
     (gM.cover x)).1 _ (s3_9 _ (Classical.choose_spec (gM.cover x)).2))
     ((s3_R d hd).metric_posDef _ (Classical.choose_spec ((s3_R d hd).cover (g x))).1 _ (s3_9 _
       (Classical.choose_spec ((s3_R d hd).cover (g x))).2)) _) p
 obtain ⟨g, h8, h7⟩ : ∃ g : ℝ → ℝ, Tendsto g atTop (nhds 0) ∧ ∀ lam, 2 ≤ lam → conformalEnergy gM
     (s3_R d hd) p (s3_D d lam ∘ q) ≤ g lam := by
   rcases lt_trichotomy p (d : ℝ) with hlt | rfl | h8
   · obtain ⟨C, -, hC⟩ := h0 p hp hlt
     exact ⟨_, by simpa using (tendsto_rpow_neg_atTop hp).const_mul C, hC⟩
   · obtain ⟨C, -, hC⟩ := h3
     exact ⟨_, by simpa using ((tendsto_log_div_rpow_pos h6).congr'
       ((eventually_gt_atTop 0).mono fun l hl => by
         rw [div_eq_mul_inv, mul_comm, s3_rc])).const_mul C, hC⟩
   · obtain ⟨C, -, hC⟩ := h2 p h8
     exact ⟨_, by simpa using (tendsto_rpow_neg_atTop h6).const_mul C, hC⟩
 have ht := squeeze_zero' (of_forall fun _ => h9 _) ((eventually_ge_atTop 2).mono h7) h8
 have h4 : ∀ (P : (s3_S d → s3_S d) → Prop), (∀ l : ℝ, 0 < l → P (s3_D d l ∘ q)) → (⨅ f : { f // P
     f }, conformalEnergy gM (s3_R d hd) p f.1) = 0 := fun P hP =>
   le_antisymm (le_of_forall_pos_le_add fun e he => by
     obtain ⟨L, hL⟩ := (tendsto_atTop.mp ht e he); have hl := hL (max 2 L) (le_max_right 2 L)
     rw [dist_eq, sub_zero, abs_of_nonneg (h9 _)] at hl
     simpa using (ciInf_le ⟨0, fun _ ⟨f, h⟩ => h ▸ h9 f.1⟩ ⟨_, hP _ (by positivity)⟩).trans hl.le)
     (iInf_nonneg fun f => h9 f.1)
 exact ⟨h4 _ h1, h4 _ fun l hl => (h1 l hl).choose_spec.2.2.1.1⟩
end

/-- Standard oriented south-pole and north-pole stereographic atlas on `UnitSphere d`, mapping into
the open upper half-space `{v ∈ HalfSpace d : 0 < v_0}` via `(u_0, u') ↦ (exp u_0, u')`. -/
def HasStereographicAtlas (d : ℕ) (gM : OrientedRiemannianStructure d (UnitSphere d)) : Prop :=
  ∃ eS eN : OpenPartialHomeomorph (UnitSphere d) (HalfSpace d),
    gM.charts = {eS, eN} ∧ eS.source = { x | x.1 0 ≠ 1 } ∧ eN.source = { x | x.1 0 ≠ -1 } ∧
    eS.target = { v | ∀ i : Fin d, i.1 = 0 → 0 < v.1 i } ∧
    eN.target = { v | ∀ i : Fin d, i.1 = 0 → 0 < v.1 i } ∧
    (∀ x : UnitSphere d, ∀ i : Fin d, (eS x).1 i =
      let t := x.1 i.succ / (1 - x.1 0)
      @ite ℝ (i.1 = 0) (Classical.propDecidable _) (Real.exp t) t) ∧
    (∀ x : UnitSphere d, ∀ i : Fin d, (eN x).1 i =
      let t := (if i.1 = 0 then (-1 : ℝ) else 1) * x.1 i.succ / (1 + x.1 0)
      @ite ℝ (i.1 = 0) (Classical.propDecidable _) (Real.exp t) t) ∧
    (∀ v : HalfSpace d,
      let u : Fin d → ℝ := fun i =>
        @ite ℝ (i.1 = 0) (Classical.propDecidable _) (Real.log (v.1 i)) (v.1 i)
      (eS.symm v).1 = Fin.cases ((∑ k, u k ^ 2 - 1) / (1 + ∑ k, u k ^ 2))
        (fun j => 2 * u j / (1 + ∑ k, u k ^ 2)) ∧
      (eN.symm v).1 = Fin.cases ((1 - ∑ k, u k ^ 2) / (1 + ∑ k, u k ^ 2))
        (fun j => 2 * (if j.1 = 0 then (-1 : ℝ) else 1) * u j /
          (1 + ∑ k, u k ^ 2)))

/-- Canonical closed round unit-sphere Riemannian structure `g_∘` on `UnitSphere d`, expressed in
both stereographic charts by the round conformal factor `4 / (1 + ∑ u_k^2)^2`. -/
def IsRoundSphere (d : ℕ) (g₀ : OrientedRiemannianStructure d (UnitSphere d)) : Prop :=
  HasStereographicAtlas d g₀ ∧
    ∀ e : OpenPartialHomeomorph (UnitSphere d) (HalfSpace d), ∀ v : Fin d → ℝ,
      let u : Fin d → ℝ := fun i =>
        @ite ℝ (i.1 = 0) (Classical.propDecidable _) (Real.log (v i)) (v i)
      let J : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun i =>
        if i.1 = 0 then Real.exp (-u i) else 1
      g₀.metric e v = J.transpose * ((4 / (1 + ∑ k, u k ^ 2) ^ 2) • 1) * J

/-- Smooth closed deformed sphere structure `g_M` on `UnitSphere d` (`d ≥ 3`) with stereographic
atlas, anisotropic south-pole bump `(4/(1+|u|^2)^2) diag(1 + 3 χ(|u|^2), 1, ..., 1)` on `{|u| ≤ 1}`,
and non-conformally-flat north-pole Cotton (`d = 3`) or Weyl (`d ≥ 4`) metric on `{|w| ≤ 1}`. -/
def IsDeformedSphere (d : ℕ) (gM : OrientedRiemannianStructure d (UnitSphere d)) : Prop :=
  3 ≤ d ∧ HasStereographicAtlas d gM ∧
    (∀ e ∈ gM.charts, e.source = { x | x.1 0 ≠ 1 } → ∀ u : Fin d → ℝ, ∑ k, u k ^ 2 ≤ 1 →
      let v : Fin d → ℝ := fun i =>
        @ite ℝ (i.1 = 0) (Classical.propDecidable _) (Real.exp (u i)) (u i)
      let J : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun i =>
        if i.1 = 0 then Real.exp (-u i) else 1
      gM.metric e v = J.transpose * ((4 / (1 + ∑ k, u k ^ 2) ^ 2) • Matrix.diagonal fun i =>
        1 + @ite ℝ (i.1 = 0) (Classical.propDecidable _) (3 * radialCutoff (∑ k, u k ^ 2)) 0) *
        J) ∧
    (∀ e ∈ gM.charts, e.source = { x | x.1 0 ≠ -1 } → ∀ w : Fin d → ℝ, ∑ k, w k ^ 2 ≤ 1 →
      let v : Fin d → ℝ := fun i =>
        @ite ℝ (i.1 = 0) (Classical.propDecidable _) (Real.exp (w i)) (w i)
      let J : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun i =>
        if i.1 = 0 then Real.exp (-w i) else 1
      let B : Matrix (Fin d) (Fin d) ℝ := match d, w with
        | 3, w3 => cottonObstructionMetric w3
        | d', w' => weylObstructionMetric d' w'
      gM.metric e v = J.transpose * ((4 / (1 + ∑ k, w k ^ 2) ^ 2) • B) * J)
private lemma s3_pub_atlas_iff {d : ℕ} {gM : OrientedRiemannianStructure d (UnitSphere d)} :
    HasStereographicAtlas d gM ↔ s3_hasStereo d gM := by
  refine ⟨fun ⟨eS, eN, hc, hsS, hsN, _, _, hfS, hfN, hsym⟩ => ?_,
    fun hc => ⟨stereoSouthChart d, stereoNorthChart d, hc, rfl, rfl, rfl, rfl,
      fun _ _ => rfl, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩⟩
  have h1 : eS = stereoSouthChart d := OpenPartialHomeomorph.ext _ _
    (fun x => Subtype.ext (funext (hfS x))) (fun v => Subtype.ext (hsym v).1) hsS
  have h2 : eN = stereoNorthChart d := OpenPartialHomeomorph.ext _ _
    (fun x => Subtype.ext (funext (hfN x))) (fun v => Subtype.ext (hsym v).2) hsN
  rwa [h1, h2] at hc
private lemma s3_chart_ne (d : ℕ) : stereoSouthChart d ≠ stereoNorthChart d := fun h => by
  have : northPole d ∈ (stereoSouthChart d).source := by
    rw [h]; exact show (northPole d).1 0 ≠ -1 by simp [northPole]; norm_num
  exact this (by simp [northPole])
private lemma s3_pub_round_iff {d : ℕ} (hd : 2 ≤ d)
    {g₀ : OrientedRiemannianStructure d (UnitSphere d)} :
    IsRoundSphere d g₀ ↔ g₀ = roundSphere d hd := by
  have hrm : ∀ e v, (roundSphere d hd).metric e v = (expShiftJacInv (logUnshift v)).transpose *
      ((4 / (1 + ∑ k, logUnshift v k ^ 2) ^ 2) • 1) * expShiftJacInv (logUnshift v) :=
    fun e v => by
      dsimp only [roundSphere, mkSphereMetric, shiftMetric, roundRawMetric]
      by_cases he : e = stereoSouthChart d <;> [rw [if_pos he]; rw [if_neg he]]
  refine ⟨fun ⟨ha, hm⟩ => ?_, fun h => h ▸ ⟨s3_pub_atlas_iff.mpr rfl, hrm⟩⟩
  have hc : g₀.charts = (roundSphere d hd).charts := s3_pub_atlas_iff.mp ha
  have hme : g₀.metric = (roundSphere d hd).metric := funext fun e => funext fun v =>
    (hm e v).trans (hrm e v).symm
  have hnp : ∀ g : OrientedRiemannianStructure d (UnitSphere d), s3_hasStereo d g →
      ∀ t : Set (UnitSphere d), MeasurableSet t → t ⊆ {northPole d} → g.vol t = 0 :=
    fun g hg t ht hts => by
      rw [g.vol_chart (stereoNorthChart d) (by rw [hg]; exact Or.inr rfl) t ht fun x hx => by
        rw [Set.mem_singleton_iff.mp (hts hx)]
        exact show (northPole d).1 0 ≠ -1 by simp [northPole]; norm_num]
      have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
      refine MeasureTheory.setLIntegral_measure_zero _ _ (MeasureTheory.measure_mono_null
        (Set.image_mono hts) ?_)
      rw [Set.image_singleton]; exact MeasureTheory.measure_singleton _
  have hv : g₀.vol = (roundSphere d hd).vol := MeasureTheory.Measure.ext fun s hs => by
    have hsn : MeasurableSet ({northPole d} : Set (UnitSphere d)) := measurableSet_singleton _
    have hsub : s \ {northPole d} ⊆ (stereoSouthChart d).source := fun x hx =>
      fun h1 => hx.2 ((unitSphere_eq_northPole_iff x).mpr h1)
    rw [← Set.sdiff_union_inter s {northPole d},
      MeasureTheory.measure_union (disjoint_sdiff_self_left.mono_right Set.inter_subset_right)
        (hs.inter hsn),
      MeasureTheory.measure_union (disjoint_sdiff_self_left.mono_right Set.inter_subset_right)
        (hs.inter hsn),
      hnp g₀ hc _ (hs.inter hsn) Set.inter_subset_right,
      hnp (roundSphere d hd) rfl _ (hs.inter hsn) Set.inter_subset_right, add_zero, add_zero,
      g₀.vol_chart (stereoSouthChart d) (by rw [hc]; exact Or.inl rfl) _ (hs.diff hsn) hsub,
      (roundSphere d hd).vol_chart (stereoSouthChart d) (Or.inl rfl) _ (hs.diff hsn) hsub, hme]
  cases g₀; cases hc; cases hme; cases hv; rfl
private lemma s3_pub_deformed {d : ℕ} (hd : 3 ≤ d) : IsDeformedSphere d (deformedSphere d hd) := by
  refine ⟨hd, s3_pub_atlas_iff.mpr rfl, fun e he hs u hu => ?_, fun e he hs w hw => ?_⟩
  · rcases he with rfl | rfl
    · dsimp only [deformedSphere, mkSphereMetric, shiftMetric, deformedRawSouth, southBump]
      have hlu : logUnshift (expShift u) = u := logUnshift_expShift u
      rw [if_pos rfl]; change (expShiftJacInv (logUnshift (expShift u))).transpose *
        deformedRawSouth d hd (logUnshift (expShift u)) *
        expShiftJacInv (logUnshift (expShift u)) = _
      rw [hlu]; dsimp only [deformedRawSouth, southBump]; rw [if_pos hu]; rfl
    · exfalso; have : northPole d ∈ ({ x : UnitSphere d | x.1 0 ≠ 1 } : Set _) := by
        rw [← hs]; exact show (northPole d).1 0 ≠ -1 by simp [northPole]; norm_num
      exact this (by simp [northPole])
  · rcases he with rfl | rfl
    · exfalso; have : southPole d ∈ ({ x : UnitSphere d | x.1 0 ≠ -1 } : Set _) := by
        rw [← hs]; exact show (southPole d).1 0 ≠ 1 by simp [southPole]; norm_num
      exact this (by simp [southPole])
    · dsimp only [deformedSphere, mkSphereMetric, shiftMetric, s3_deformedRawNorth]
      have hlw : logUnshift (expShift w) = w := logUnshift_expShift w
      rw [if_neg (s3_chart_ne d).symm]
      change (expShiftJacInv (logUnshift (expShift w))).transpose *
        s3_deformedRawNorth d hd (logUnshift (expShift w)) *
        expShiftJacInv (logUnshift (expShift w)) = _
      rw [hlw]; dsimp only [s3_deformedRawNorth]; rw [if_pos hw]
      rcases d with _ | _ | _ | _ | n
      · omega
      · omega
      · omega
      · have hb : s3_northBump 3 hd w = cottonObstructionMetric w := by
          ext i j; simp [s3_northBump, cottonObstructionMetric]
        rw [hb]; rfl
      · have hb : s3_northBump (n + 4) hd w = weylObstructionMetric (n + 4) w := by
          ext i j; simp [s3_northBump, weylObstructionMetric]
        rw [hb]; rfl

/-- For every `d ≥ 2` and `λ > 0`, the round sphere structure `IsRoundSphere d` exists, is a
closed manifold with `HasStereographicAtlas d`, and admits `mobiusDilation d lam` as an
orientation-preserving smooth conformal diffeomorphism fixing `southPole d` and `northPole d`. -/
theorem mobiusDilation_isSmoothOrientedDiffeo {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam) :
    (∃ g₀ : OrientedRiemannianStructure d (UnitSphere d), IsRoundSphere d g₀) ∧
    ∀ g₀ : OrientedRiemannianStructure d (UnitSphere d), IsRoundSphere d g₀ →
      IsClosedManifold g₀ ∧ HasStereographicAtlas d g₀ ∧
      IsSmoothOrientedDiffeo g₀ g₀ (mobiusDilation d lam) ∧
      IsSmoothConformalImmersion g₀ g₀ (mobiusDilation d lam) ∧
      mobiusDilation d lam (southPole d) = southPole d ∧
      mobiusDilation d lam (northPole d) = northPole d := by
  refine ⟨⟨roundSphere d hd, (s3_pub_round_iff hd).mpr rfl⟩, fun g₀ hg₀ => ?_⟩
  rw [(s3_pub_round_iff hd).mp hg₀]
  have h := s3_mob_diffeo_p hd hlam
  exact ⟨h.1, s3_pub_atlas_iff.mpr h.2.1, h.2.2⟩

/-- Universal all-regime twisted Mobius diffeomorphism energy decay on the closed sphere `S^d`
(`d ≥ 2`): for any metric `gM` with `HasStereographicAtlas d gM` and round `g₀`, a single
whitening diffeomorphism `Φ` yields `E_p(ψ_λ ∘ Φ) = O(λ^{-d})`, `O(λ^{-d} log λ)`, `O(λ^{-p})`. -/
theorem closed_sphere_universal_diffeo_energy_decay {d : ℕ} (hd : 2 ≤ d)
    (gM g₀ : OrientedRiemannianStructure d (UnitSphere d))
    (hatlas : HasStereographicAtlas d gM) (hg₀ : IsRoundSphere d g₀) :
    IsClosedManifold gM ∧
    ∃ Φ : UnitSphere d → UnitSphere d,
      IsSmoothOrientedDiffeo gM gM Φ ∧
      Φ (southPole d) = southPole d ∧ Φ (northPole d) = northPole d ∧
      (∀ lam : ℝ, 0 < lam → IsSmoothOrientedDiffeo gM g₀ (mobiusDilation d lam ∘ Φ)) ∧
      (∀ p : ℝ, (d : ℝ) < p → ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 2 ≤ lam →
        conformalEnergy gM g₀ p (mobiusDilation d lam ∘ Φ) ≤ C * lam ^ (-(d : ℝ))) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 2 ≤ lam →
        conformalEnergy gM g₀ (d : ℝ) (mobiusDilation d lam ∘ Φ) ≤
          C * (lam ^ (-(d : ℝ)) * Real.log lam)) ∧
      (∀ p : ℝ, 0 < p → p < (d : ℝ) → ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 2 ≤ lam →
        conformalEnergy gM g₀ p (mobiusDilation d lam ∘ Φ) ≤ C * lam ^ (-p)) := by
  rw [(s3_pub_round_iff hd).mp hg₀]; exact s3_univ_decay_p hd gM (s3_pub_atlas_iff.mp hatlas)

/-- Universal vanishing `inf E_p = 0` over orientation-preserving smooth diffeomorphisms (and over
all smooth immersions) from `(S^d, gM)` to `(S^d, g₀)` for every `d ≥ 2` and every `p > 0`. -/
theorem closed_sphere_universal_diffeo_inf_zero {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p)
    (gM g₀ : OrientedRiemannianStructure d (UnitSphere d))
    (hatlas : HasStereographicAtlas d gM) (hg₀ : IsRoundSphere d g₀) :
    (⨅ f : { f : UnitSphere d → UnitSphere d // IsSmoothOrientedDiffeo gM g₀ f },
      conformalEnergy gM g₀ p f.1) = 0 ∧
    (⨅ f : { f : UnitSphere d → UnitSphere d // IsSmoothImmersion gM g₀ f },
      conformalEnergy gM g₀ p f.1) = 0 := by
  rw [(s3_pub_round_iff hd).mp hg₀]; exact s3_univ_inf_p hd hp gM (s3_pub_atlas_iff.mp hatlas)

/-- Higher-dimensional closed-sphere diffeomorphism disproof (`d ≥ 3`, all `p > 0`): deformed and
round metrics `(S^d, gM)` and `(S^d, g₀)` satisfy `inf_{Diff_+^∞} E_p = inf_F E_p = 0`, yet no
smooth conformal immersion `(S^d, gM) → (S^d, g₀)` exists. -/
theorem closed_sphere_diffeo_disproof_all_dim {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) :
    (∃ gM g₀ : OrientedRiemannianStructure d (UnitSphere d),
      IsDeformedSphere d gM ∧ IsRoundSphere d g₀) ∧
    ∀ gM g₀ : OrientedRiemannianStructure d (UnitSphere d),
      IsDeformedSphere d gM → IsRoundSphere d g₀ →
      IsClosedManifold gM ∧ HasStereographicAtlas d gM ∧ IsClosedManifold g₀ ∧
      (∃ f : UnitSphere d → UnitSphere d, IsSmoothOrientedDiffeo gM g₀ f) ∧
      (⨅ f : { f : UnitSphere d → UnitSphere d // IsSmoothOrientedDiffeo gM g₀ f },
        conformalEnergy gM g₀ p f.1) = 0 ∧
      (⨅ f : { f : UnitSphere d → UnitSphere d // IsSmoothImmersion gM g₀ f },
        conformalEnergy gM g₀ p f.1) = 0 ∧
      ¬ ∃ f : UnitSphere d → UnitSphere d, IsSmoothConformalImmersion gM g₀ f := by
  have hd2 : 2 ≤ d := Nat.le_of_succ_le hd; have hd1 : 1 ≤ d := by omega
  refine ⟨⟨deformedSphere d hd, roundSphere d hd2, s3_pub_deformed hd,
    (s3_pub_round_iff hd2).mpr rfl⟩, fun gM g₀ ⟨_, hat, _, hN⟩ hg₀ => ?_⟩
  rw [(s3_pub_round_iff hd2).mp hg₀]
  have ha := s3_pub_atlas_iff.mp hat
  have hi := s3_univ_inf_p hd2 hp gM ha
  have hdec := s3_univ_decay_p hd2 gM ha
  obtain ⟨Φ, _, _, _, hΦ, _⟩ := hdec.2
  refine ⟨hdec.1, hat, (s3_mob_diffeo_p hd2 zero_lt_one).1, ⟨_, hΦ 1 zero_lt_one⟩, hi.1, hi.2,
    fun ⟨f, hm, hcf⟩ => ?_⟩
  set gN := roundSphere d hd2
  have heN : stereoNorthChart d ∈ gM.charts := by rw [ha]; exact Or.inr rfl
  obtain ⟨e, he, hfx⟩ := gN.cover (f (northPole d))
  let rp := chartRep (stereoNorthChart d) e f
  let F : (Fin d → ℝ) → Fin d → ℝ := logUnshift ∘ rp ∘ expShift
  have hrc : ∀ w, f (s3_northPt w) ∈ e.source →
      ContDiffAt ℝ (⊤ : ℕ∞) rp (expShift w) ∧ rp (expShift w) = (e (f (s3_northPt w))).1 ∧
        rp (expShift w) ∈ PosHalfSpace d := fun w hfw => by
    have hew : (stereoNorthChart d (s3_northPt w)).1 = expShift w :=
      congrArg expShift (rawNorth_northPt w).2
    have heq : rp (expShift w) = (e (f (s3_northPt w))).1 :=
      hew ▸ chartRep_apply_chart _ e f (rawNorth_northPt w).1
    exact ⟨(hew ▸ (hm.2 _ _ heN (rawNorth_northPt w).1 e he hfw).1).contDiffAt
      (halfSpace_mem_nhds (expShift_mem_pos w)), heq,
      heq ▸ by have m := e.map_source hfw; rcases he with rfl | rfl <;> exact m⟩
  have hf0 : f (s3_northPt 0) ∈ e.source := by
    rw [show s3_northPt (0 : Fin d → ℝ) = northPole d from s3_ac d]; exact hfx
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞) F 0 := (contDiffAt_logUnshift (hrc 0 hf0).2.2).comp 0
    ((hrc 0 hf0).1.comp 0 (s3_af d).contDiffAt)
  have hlc : ∀ᶠ w in nhds (0 : Fin d → ℝ), ∃ c : ℝ, 0 < c ∧
      (LinearMap.toMatrix' (fderiv ℝ F w).toLinearMap).transpose *
        LinearMap.toMatrix' (fderiv ℝ F w).toLinearMap =
      (c ^ 2) • (match d, w with
        | 3, w3 => cottonObstructionMetric w3
        | d', w' => weylObstructionMetric d' w') := by
    refine Filter.eventually_of_mem (Filter.inter_mem
      ((isOpen_lt (continuous_finsetSum _ fun k _ => (continuous_apply k).pow 2)
        continuous_const).mem_nhds (show ∑ k : Fin d, (0 : Fin d → ℝ) k ^ 2 < 1 by simp))
      ((hm.1.comp (s3_w d)).continuousAt.tendsto (e.open_source.mem_nhds hf0)))
      fun w ⟨hw1, hfw⟩ => ?_
    obtain ⟨hrw, hre, hrp⟩ := hrc w hfw
    obtain ⟨c, hc, hce⟩ := hcf (s3_northPt w) _ heN (rawNorth_northPt w).1 e he hfw
    have hew : (stereoNorthChart d (s3_northPt w)).1 = expShift w :=
      congrArg expShift (rawNorth_northPt w).2
    have hdF : LinearMap.toMatrix' (fderiv ℝ F w).toLinearMap =
        expShiftJacInv (F w) * localJacobian (stereoNorthChart d) e f (s3_northPt w) *
          expShiftJac w := by
      rw [((s3_ai hrp).comp w ((hrw.differentiableAt (by simp)).hasFDerivAt.comp w
        (s3_ah w))).fderiv]; unfold localJacobian
      rw [hew, fderivWithin_eq_fderiv (uniqueDiffOn_halfSpace d _ (s3_expShift_mem_half w))
        (hrw.differentiableAt (by simp))]
      change LinearMap.toMatrix' (LinearMap.comp _ (LinearMap.comp _ _)) = _
      simp only [LinearMap.toMatrix'_comp, LinearMap.coe_toContinuousLinearMap,
        LinearMap.toMatrix'_toLin', Matrix.mul_assoc]; rfl
    have hhl : logUnshift (e (f (s3_northPt w))).1 = F w := congrArg logUnshift hre.symm
    have hgN_eq : gN.metric e (e (f (s3_northPt w))).1 = (4 / (1 + ∑ k, F w k ^ 2) ^ 2) •
        ((expShiftJacInv (F w)).transpose * expShiftJacInv (F w)) := by
      rcases he with rfl | rfl <;>
        simp [gN, roundSphere, mkSphereMetric, shiftMetric, roundRawMetric, hhl]
    let Bm : Matrix (Fin d) (Fin d) ℝ := match d, w with
      | 3, w3 => cottonObstructionMetric w3
      | d', w' => weylObstructionMetric d' w'
    have hgM_eq : gM.metric (stereoNorthChart d) (expShift w) = (expShiftJacInv w).transpose *
        ((4 / (1 + ∑ k, w k ^ 2) ^ 2) • Bm) * expShiftJacInv w :=
      by rcases d with _ | _ | _ | _ | n <;> exact hN (stereoNorthChart _) heN rfl w (le_of_lt hw1)
    rw [hgN_eq, hew, hgM_eq] at hce
    have heq := congrArg (fun X => (expShiftJac w).transpose * X * expShiftJac w) hce
    have hji2 : (expShiftJac w).transpose * (expShiftJacInv w).transpose = 1 := by
      rw [← Matrix.transpose_mul, (expShiftJac_mul_inv w).2, Matrix.transpose_one]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul] at heq
    rw [show (expShiftJac w).transpose * ((expShiftJacInv w).transpose * Bm * expShiftJacInv w) *
        expShiftJac w = Bm by
        calc (expShiftJac w).transpose * ((expShiftJacInv w).transpose * Bm * expShiftJacInv w) *
              expShiftJac w = ((expShiftJac w).transpose * (expShiftJacInv w).transpose) * Bm *
              (expShiftJacInv w * expShiftJac w) := by simp only [Matrix.mul_assoc]
          _ = Bm := by rw [(expShiftJac_mul_inv w).2, hji2, Matrix.one_mul, Matrix.mul_one],
      show (expShiftJac w).transpose * ((localJacobian _ e f _).transpose *
        ((expShiftJacInv (F w)).transpose * expShiftJacInv (F w)) * localJacobian _ e f _) *
        expShiftJac w = (LinearMap.toMatrix' (fderiv ℝ F w).toLinearMap).transpose *
        LinearMap.toMatrix' (fderiv ℝ F w).toLinearMap by
        rw [hdF]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]] at heq
    set a2 := 1 + ∑ k, F w k ^ 2; set a1 := 1 + ∑ k, w k ^ 2
    have ha2 : 0 < a2 := add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have ha1 : 0 < a1 := add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h3 := congrArg ((a2 ^ 2 / 4 : ℝ) • ·) heq; simp only [smul_smul] at h3
    have := ha1.ne'; have := ha2.ne'
    exact ⟨c * a2 / a1, by positivity, by
      rwa [show a2 ^ 2 / 4 * (4 / a2 ^ 2) = 1 by field_simp, one_smul,
        show a2 ^ 2 / 4 * (c ^ 2 * (4 / a1 ^ 2)) = (c * a2 / a1) ^ 2 by field_simp] at h3⟩
  rcases d with _ | _ | _ | _ | n
  · omega
  · omega
  · omega
  · exact not_localConformalImmersion_cottonObstruction F
      (hcd.of_le (by norm_cast)) hlc
  · exact not_localConformalImmersion_weylObstruction (by omega) F
      (hcd.of_le (by norm_cast)) hlc

section
open Real Set Matrix MeasureTheory Filter
private abbrev s5_V := Fin 2 → ℝ
private abbrev s5_Z := Fin 2 → ℤ
private abbrev s5_MZ := Matrix (Fin 2) (Fin 2) ℤ
private abbrev s5_MR := Matrix (Fin 2) (Fin 2) ℝ
private noncomputable abbrev s5_τ : ℝ := 2 * Real.pi
private noncomputable abbrev s5_mr (M : s5_MZ) : s5_MR := M.map (Int.cast : ℤ → ℝ)
private noncomputable abbrev s5_zr (m : s5_Z) : s5_V := fun i => (m i : ℝ)
private noncomputable abbrev s5_jm (F : s5_V → s5_V) (u : s5_V) : s5_MR :=
 LinearMap.toMatrix' (fderiv ℝ F u).toLinearMap
private noncomputable abbrev s5_g (L : ℝ) : s5_MR := diagonal ![1, L ^ 2]
private noncomputable abbrev s5_qf (L₁ L₂ : ℝ) (A : s5_MR) : ℝ :=
 (L₁ * A 0 0 - L₂ * A 1 1) ^ 2 + (A 0 1 + L₁ * L₂ * A 1 0) ^ 2
private lemma s5_iz {m : ℤ} (h : |(m : ℝ)| < 1) : m = 0 :=
 Int.abs_lt_one_iff.mp (by exact_mod_cast h)
private lemma s5_hsp {v : s5_V} (h : 0 < v 0) : v ∈ HalfSpace 2 :=
 fun i hi => by fin_cases i <;> [exact h.le; exact absurd hi one_ne_zero]
private lemma s5_oa {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) (c r : ℝ) :
   IsOpen { x | |f x - c| < r } :=
 isOpen_lt (continuous_abs.comp (hf.sub continuous_const)) continuous_const
private noncomputable def s5_cp (t : ℝ) : UnitSphere 1 :=
 ⟨![cos (s5_τ * t), sin (s5_τ * t)], (Fin.sum_univ_two _).trans (cos_sq_add_sin_sq (s5_τ * t))⟩
private lemma s5_cpc : Continuous s5_cp :=
 Continuous.subtype_mk (continuous_pi fun i => by fin_cases i <;> dsimp <;> fun_prop) _
private lemma s5_cpi (t : ℝ) (m : ℤ) : s5_cp (t + m) = s5_cp t := by
 have h : s5_τ * (t + m) = s5_τ * t + m * s5_τ := by ring
 exact Subtype.ext (funext fun i => by
   fin_cases i <;> simp [s5_cp, s5_τ, h, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi])
private lemma s5_cpe {s t : ℝ} : s5_cp s = s5_cp t ↔ ∃ m : ℤ, s = t + m := by
 refine ⟨fun h => ?_, fun ⟨m, hm⟩ => hm ▸ s5_cpi t m⟩
 have hc : cos (s5_τ * s) = cos (s5_τ * t) := congrFun (congrArg Subtype.val h) 0
 have hs : sin (s5_τ * s) = sin (s5_τ * t) := congrFun (congrArg Subtype.val h) 1
 have hp : s5_τ ≠ 0 := mul_ne_zero two_ne_zero pi_ne_zero
 rcases cos_eq_cos_iff.mp hc with ⟨k, hk | hk⟩
 · have : s - t = -k := mul_left_cancel₀ hp (by dsimp [s5_τ] at *; linarith)
   exact ⟨-k, by push_cast; linarith⟩
 · rw [show s5_τ * s = -(s5_τ * t) + k * (2 * Real.pi) by dsimp [s5_τ] at *; linarith,
     sin_add_int_mul_two_pi, sin_neg] at hs
   obtain ⟨n, hn⟩ := sin_eq_zero_iff.mp (by linarith : sin (s5_τ * t) = 0)
   have : 2 * t = n := mul_right_cancel₀ pi_ne_zero (by dsimp [s5_τ] at hn; linarith)
   have : s + t = k := mul_left_cancel₀ hp (by dsimp [s5_τ] at *; linarith)
   exact ⟨k - n, by push_cast; linarith⟩
private lemma s5_cpcl {s t : ℝ} (hp : s5_cp s = s5_cp t) (h : |s - t| < 1) : s = t := by
 obtain ⟨m, hm⟩ := s5_cpe.mp hp
 simp [hm, s5_iz (m := m) (by rwa [show (m : ℝ) = s - t by linarith])]
private lemma s5_cps : Function.Surjective s5_cp := fun z => by
 have hz : z.1 0 ^ 2 + z.1 1 ^ 2 = 1 := by simpa [Fin.sum_univ_two] using z.2
 have h0 := abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg (z.1 1)]) :
   |z.1 0| ≤ 1)
 have hc := cos_arccos h0.1 h0.2
 have hs : sin (arccos (z.1 0)) = |z.1 1| := by
   rw [sin_arccos, show 1 - z.1 0 ^ 2 = z.1 1 ^ 2 by linarith, sqrt_sq_eq_abs]
 set θ := if 0 ≤ z.1 1 then arccos (z.1 0) else -arccos (z.1 0)
 have hm : s5_τ * (θ / s5_τ) = θ := mul_div_cancel₀ θ (mul_ne_zero two_ne_zero pi_ne_zero)
 refine ⟨θ / s5_τ, Subtype.ext (funext fun i => ?_)⟩
 fin_cases i <;> dsimp [s5_cp] <;> rw [hm] <;> by_cases h : 0 ≤ z.1 1 <;>
   simp [θ, h, hc, hs, abs_of_nonneg, abs_of_neg, lt_of_not_ge]
private noncomputable def s5_arc (a : ℝ) : Set (UnitSphere 1) :=
 { z | 0 < z.1 0 * cos (s5_τ * a) + z.1 1 * sin (s5_τ * a) }
private lemma s5_oarc {X : Type*} [TopologicalSpace X] {g : X → UnitSphere 1} (hg : Continuous g)
   (a : ℝ) : IsOpen { x | g x ∈ s5_arc a } :=
 isOpen_lt continuous_const ((((continuous_apply 0).comp (continuous_subtype_val.comp hg)).mul
   continuous_const).add (((continuous_apply 1).comp (continuous_subtype_val.comp hg)).mul
     continuous_const))
private noncomputable def s5_ai (a : ℝ) (z : UnitSphere 1) : ℝ :=
 a + arcsin (-z.1 0 * sin (s5_τ * a) + z.1 1 * cos (s5_τ * a)) / s5_τ
private lemma s5_ai2c {X : Type*} [TopologicalSpace X] {a : X → ℝ} {g : X → UnitSphere 1}
   (ha : Continuous a) (hg : Continuous g) : Continuous fun x => s5_ai (a x) (g x) := by
 have p := continuous_subtype_val.comp hg; have θ := (continuous_const (y := s5_τ)).mul ha
 exact ha.add ((continuous_arcsin.comp (((((continuous_apply 0).comp p).neg).mul
   (continuous_sin.comp θ)).add (((continuous_apply 1).comp p).mul
     (continuous_cos.comp θ)))).div_const _)
private lemma s5_aic (c : ℝ) : Continuous (s5_ai c) := s5_ai2c continuous_const continuous_id
private lemma s5_ainv (a : ℝ) {z : UnitSphere 1} (hz : z ∈ s5_arc a) :
   s5_cp (s5_ai a z) = z ∧ |s5_ai a z - a| < 1 / 4 := by
 have hn : z.1 0 ^ 2 + z.1 1 ^ 2 = 1 := by simpa [Fin.sum_univ_two] using z.2
 set c := cos (s5_τ * a); set s := sin (s5_τ * a)
 have cs : c ^ 2 + s ^ 2 = 1 := cos_sq_add_sin_sq _
 set u := z.1 0 * c + z.1 1 * s; set v := -z.1 0 * s + z.1 1 * c; have hu : 0 < u := hz
 have : u ^ 2 + v ^ 2 = 1 := by linear_combination (c ^ 2 + s ^ 2) * hn + cs
 have hv : -1 < v ∧ v < 1 := ⟨by nlinarith [sq_pos_of_pos hu], by nlinarith [sq_pos_of_pos hu]⟩
 have hs := sin_arcsin hv.1.le hv.2.le
 have hc : cos (arcsin v) = u := by
   rw [cos_arcsin, show 1 - v ^ 2 = u ^ 2 by linarith, sqrt_sq hu.le]
 have hp : 0 < s5_τ := by dsimp [s5_τ]; positivity
 have ha : s5_τ * s5_ai a z = s5_τ * a + arcsin v := by dsimp [s5_ai, v, c, s]; field_simp
 refine ⟨Subtype.ext (funext fun i => ?_), ?_⟩
 · fin_cases i <;> dsimp [s5_cp] <;> rw [ha]
   · rw [cos_add, hc, hs]; dsimp [u, v]; linear_combination z.1 0 * cs
   · rw [sin_add, hc, hs]; dsimp [u, v]; linear_combination z.1 1 * cs
 · rw [show s5_ai a z - a = arcsin v / s5_τ by dsimp [s5_ai, v, c, s]; ring,
     abs_div, abs_of_pos hp, div_lt_iff₀ hp, abs_lt]
   exact ⟨by linarith [neg_pi_div_two_lt_arcsin.mpr hv.1],
     by linarith [arcsin_lt_pi_div_two.mpr hv.2]⟩
private lemma s5_arinv (a t : ℝ) (ht : |t - a| < 1 / 4) :
   s5_cp t ∈ s5_arc a ∧ s5_ai a (s5_cp t) = t := by
 have hp : 0 < s5_τ := by dsimp [s5_τ]; positivity
 have hθ := abs_lt.mp (show |s5_τ * (t - a)| < Real.pi / 2 by
   rw [abs_mul, abs_of_pos hp]; nlinarith [ht, pi_pos])
 have hd : s5_τ * (t - a) = s5_τ * t - s5_τ * a := by ring
 refine ⟨by unfold s5_arc; dsimp [s5_cp]; rw [← cos_sub, ← hd]; exact cos_pos_of_mem_Ioo hθ, ?_⟩
 dsimp [s5_ai, s5_cp]
 rw [show -cos (s5_τ * t) * sin (s5_τ * a) + sin (s5_τ * t) * cos (s5_τ * a) =
   sin (s5_τ * (t - a)) by rw [hd, sin_sub]; ring, arcsin_sin hθ.1.le hθ.2.le]; field_simp; ring
end

/-- The closed connected oriented 2-torus `T^2 = S^1 × S^1`. -/
abbrev FlatTorus : Type := UnitSphere 1 × UnitSphere 1

/-- Universal covering projection `π : ℝ^2 → T^2` with deck lattice `ℤ^2`. -/
noncomputable def torusProj (u : Fin 2 → ℝ) : FlatTorus :=
  (⟨![Real.cos (2 * Real.pi * u 0), Real.sin (2 * Real.pi * u 0)],
    (Fin.sum_univ_two _).trans (Real.cos_sq_add_sin_sq (2 * Real.pi * u 0))⟩,
   ⟨![Real.cos (2 * Real.pi * u 1), Real.sin (2 * Real.pi * u 1)],
    (Fin.sum_univ_two _).trans (Real.cos_sq_add_sin_sq (2 * Real.pi * u 1))⟩)

section
open Real Set Matrix MeasureTheory Filter
private lemma s5_peq (u : s5_V) : torusProj u = (s5_cp (u 0), s5_cp (u 1)) := rfl
private lemma s5_pc : Continuous torusProj :=
 (s5_cpc.comp (continuous_apply 0)).prodMk (s5_cpc.comp (continuous_apply 1))
private lemma s5_pint (u : s5_V) (m : s5_Z) : torusProj (u + s5_zr m) = torusProj u :=
 Prod.ext (s5_cpi (u 0) (m 0)) (s5_cpi (u 1) (m 1))
private lemma s5_ps : Function.Surjective torusProj := fun x =>
 let ⟨u0, h0⟩ := s5_cps x.1; let ⟨u1, h1⟩ := s5_cps x.2; ⟨![u0, u1], Prod.ext h0 h1⟩
private lemma s5_piff {u v : s5_V} : torusProj u = torusProj v ↔ ∃ m : s5_Z, u = v + s5_zr m :=
 ⟨fun h => let ⟨m0, h0⟩ := s5_cpe.mp (congrArg Prod.fst h)
   let ⟨m1, h1⟩ := s5_cpe.mp (congrArg Prod.snd h)
   ⟨![m0, m1], funext fun i => by fin_cases i <;> simp [h0, h1]⟩,
  fun ⟨m, hm⟩ => hm ▸ s5_pint v m⟩
private noncomputable def s5_cf (a : s5_V) (x : FlatTorus) : HalfSpace 2 :=
 ⟨![max 0 (s5_ai (a 0) x.1 - a 0 + 1), s5_ai (a 1) x.2 - a 1],
   fun i hi => by fin_cases i <;> [exact le_max_left _ _; exact absurd hi one_ne_zero]⟩
private lemma s5_cv (a : s5_V) {x : FlatTorus} (hx : x.1 ∈ s5_arc (a 0) ∧ x.2 ∈ s5_arc (a 1)) :
   (s5_cf a x).1 = ![s5_ai (a 0) x.1 - a 0 + 1, s5_ai (a 1) x.2 - a 1] :=
 funext fun i => by fin_cases i <;>
   [exact max_eq_right (by linarith [(abs_lt.mp (s5_ainv (a 0) hx.1).2).1]); rfl]
private noncomputable def torusChart (a : Fin 2 → ℝ) :
   OpenPartialHomeomorph FlatTorus (HalfSpace 2) where
 toFun := s5_cf a
 invFun v := torusProj ![v.1 0 - 1 + a 0, v.1 1 + a 1]
 source := { x : FlatTorus | x.1 ∈ s5_arc (a 0) ∧ x.2 ∈ s5_arc (a 1) }
 target := { v : HalfSpace 2 | |v.1 0 - 1| < 1 / 4 ∧ |v.1 1| < 1 / 4 }
 map_source' x hx := by
   change |(s5_cf a x).1 0 - 1| < 1 / 4 ∧ |(s5_cf a x).1 1| < 1 / 4; rw [s5_cv a hx]
   exact ⟨by simpa using (s5_ainv (a 0) hx.1).2, (s5_ainv (a 1) hx.2).2⟩
 map_target' v hv := ⟨(s5_arinv (a 0) _ (by simpa using hv.1)).1,
   (s5_arinv (a 1) _ (by simpa using hv.2)).1⟩
 left_inv' x hx := by
   rw [s5_cv a hx]
   exact Prod.ext (by simpa [s5_peq] using (s5_ainv (a 0) hx.1).1)
     (by simpa [s5_peq] using (s5_ainv (a 1) hx.2).1)
 right_inv' v hv := Subtype.ext (by
   have r0 := s5_arinv (a 0) (v.1 0 - 1 + a 0) (by simpa using hv.1)
   have r1 := s5_arinv (a 1) (v.1 1 + a 1) (by simpa using hv.2)
   rw [s5_cv a ⟨r0.1, r1.1⟩]; ext i; fin_cases i
   · change s5_ai (a 0) (s5_cp (v.1 0 - 1 + a 0)) - a 0 + 1 = v.1 0; linarith [r0.2]
   · change s5_ai (a 1) (s5_cp (v.1 1 + a 1)) - a 1 = v.1 1; linarith [r1.2])
 open_source := (s5_oarc continuous_fst (a 0)).inter (s5_oarc continuous_snd (a 1))
 open_target := (s5_oa ((continuous_apply 0).comp continuous_subtype_val) 1 (1 / 4)).inter
   (isOpen_lt (continuous_abs.comp ((continuous_apply 1).comp continuous_subtype_val))
     continuous_const)
 continuousOn_toFun := (Continuous.subtype_mk (continuous_pi fun i => by
   have := s5_aic (a 0); have := s5_aic (a 1); fin_cases i <;> dsimp <;> fun_prop) _).continuousOn
 continuousOn_invFun := (s5_pc.comp (continuous_pi fun i => by
   have c := continuous_subtype_val (p := (· ∈ HalfSpace 2))
   fin_cases i <;> [exact (((continuous_apply 0).comp c).sub continuous_const).add
     continuous_const; exact ((continuous_apply 1).comp c).add continuous_const])).continuousOn
private lemma s5_cs (a : s5_V) :
   torusProj a ∈ (torusChart a).source ∧ (torusChart a (torusProj a)).1 = ![1, 0] := by
 have r0 := s5_arinv (a 0) (a 0) (by norm_num); have r1 := s5_arinv (a 1) (a 1) (by norm_num)
 refine ⟨⟨r0.1, r1.1⟩, ?_⟩; change (s5_cf a (torusProj a)).1 = ![1, 0]
 rw [s5_cv a ⟨r0.1, r1.1⟩, s5_peq]; dsimp only []; rw [r0.2, r1.2]; ext i; fin_cases i <;> simp
private lemma s5_pcont {Y : Type*} [TopologicalSpace Y] {f : FlatTorus → Y} {F : s5_V → Y}
   (hF : Continuous F) (hf : ∀ u, f (torusProj u) = F u) : Continuous f :=
 continuous_iff_continuousAt.mpr fun x => by
   obtain ⟨a, rfl⟩ := s5_ps x
   have cc : ContinuousAt (fun y => (torusChart a y).1) (torusProj a) :=
     continuous_subtype_val.continuousAt.comp ((torusChart a).continuousOn_toFun.continuousAt
       ((torusChart a).open_source.mem_nhds (s5_cs a).1))
   have sh : Continuous fun v : s5_V => (![v 0 - 1 + a 0, v 1 + a 1] : s5_V) :=
     continuous_pi fun i => by fin_cases i <;> dsimp <;> fun_prop
   exact (ContinuousAt.comp (g := F ∘ _) (hF.comp sh).continuousAt cc).congr_of_eventuallyEq
     (eventually_of_mem ((torusChart a).open_source.mem_nhds (s5_cs a).1) fun y hy => by
       conv_lhs => rw [← (torusChart a).left_inv hy]
       exact hf _)
private lemma s5_cov (x : FlatTorus) : ∃ e ∈ range torusChart, x ∈ e.source :=
 let ⟨a, ha⟩ := s5_ps x; ⟨torusChart a, ⟨a, rfl⟩, ha ▸ (s5_cs a).1⟩
private lemma s5_ob : IsOpen { v : s5_V | |v 0 - 1| < 1 / 4 ∧ |v 1| < 1 / 4 } :=
 (s5_oa (continuous_apply 0) 1 (1 / 4)).inter
   (isOpen_lt (continuous_abs.comp (continuous_apply 1)) continuous_const)
private lemma s5_mvc (M : s5_MZ) : Continuous (s5_mr M).mulVec :=
 continuous_pi fun _ => by simp only [mulVec, dotProduct, Fin.sum_univ_two]; fun_prop
private lemma s5_cev (M : s5_MZ) {f : FlatTorus → FlatTorus}
   (hf : ∀ u, f (torusProj u) = torusProj ((s5_mr M).mulVec u)) (a b : s5_V) {x : FlatTorus}
   (h1 : x ∈ (torusChart a).source) (h2 : f x ∈ (torusChart b).source) :
   ∃ c, chartRep (torusChart a) (torusChart b) f =ᶠ[nhds (torusChart a x).1]
     fun v => (s5_mr M).mulVec v + c := by
 set v₀ := (torusChart a x).1
 have hv : |v₀ 0 - 1| < 1 / 4 ∧ |v₀ 1| < 1 / 4 := (torusChart a).map_source h1
 let sh : s5_V → s5_V := fun v => ![v 0 - 1 + a 0, v 1 + a 1]
 have li : torusProj (sh v₀) = x := (torusChart a).left_inv h1
 have b0 := s5_ainv (b 0) h2.1; have b1 := s5_ainv (b 1) h2.2
 have pe : torusProj ![s5_ai (b 0) (f x).1, s5_ai (b 1) (f x).2] =
     torusProj ((s5_mr M).mulVec (sh v₀)) := (Prod.ext b0.1 b1.1).trans (by rw [← li, hf])
 obtain ⟨m, hm⟩ := s5_piff.mp pe
 let ψ : s5_V → s5_V := fun v => (s5_mr M).mulVec (sh v) + s5_zr m
 have ψc : Continuous ψ := ((s5_mvc M).comp
   (continuous_pi fun i => by fin_cases i <;> dsimp [sh] <;> fun_prop)).add continuous_const
 have v0p : 0 < v₀ 0 := by linarith [(abs_lt.mp hv.1).1]
 have nb := ((isOpen_lt continuous_const (continuous_apply 0)).inter (s5_ob.inter
   ((s5_oa ((continuous_apply 0).comp ψc) (b 0) (1 / 4)).inter
     (s5_oa ((continuous_apply 1).comp ψc) (b 1) (1 / 4))))).mem_nhds (x := v₀)
   ⟨v0p, hv, show |ψ v₀ 0 - b 0| < 1 / 4 by dsimp only [ψ]; rw [← hm]; exact b0.2,
     show |ψ v₀ 1 - b 1| < 1 / 4 by dsimp only [ψ]; rw [← hm]; exact b1.2⟩
 refine ⟨(s5_mr M).mulVec ![-1 + a 0, a 1] + ![-b 0 + 1 + m 0, -b 1 + m 1],
   eventually_of_mem nb fun v ⟨hp, _, p0, p1⟩ => ?_⟩
 have r0 := s5_arinv (b 0) (ψ v 0) p0; have r1 := s5_arinv (b 1) (ψ v 1) p1
 have fe : f (torusProj (sh v)) = torusProj (ψ v) := by rw [hf]; exact (s5_pint _ m).symm
 simp only [chartRep, dif_pos (s5_hsp hp)]; change (s5_cf b (f (torusProj (sh v)))).1 = _
 rw [fe, s5_cv b ⟨r0.1, r1.1⟩, s5_peq]; dsimp only []; rw [r0.2, r1.2]; ext i
 fin_cases i <;> (simp only [ψ, sh, s5_zr, Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two,
   Fin.zero_eta, Fin.mk_one, Fin.isValue, cons_val_zero, cons_val_one, cons_val_fin_one]; ring)
private lemma torusChart_transition {e₁ e₂} (he₁ : e₁ ∈ range torusChart)
   (he₂ : e₂ ∈ range torusChart) {x} (hx : x ∈ e₁.source ∩ e₂.source) :
   ContDiffWithinAt ℝ (⊤ : ℕ∞) (chartRep e₁ e₂ id) (HalfSpace 2) (e₁ x).1 ∧
     localJacobian e₁ e₂ id x = 1 := by
 rcases he₁ with ⟨a, rfl⟩; rcases he₂ with ⟨b, rfl⟩
 have c1 : ∀ v, (s5_mr 1).mulVec v = v :=
   fun _ => funext fun i => by fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
 obtain ⟨c, ev⟩ := s5_cev 1 (f := id) (fun u => by rw [c1]; rfl) a b hx.1 hx.2; simp_rw [c1] at ev
 have cd : ContDiffAt ℝ (⊤ : ℕ∞) (chartRep (torusChart a) (torusChart b) id) (torusChart a x).1 :=
   (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq ev
 refine ⟨cd.contDiffWithinAt, ?_⟩
 rw [localJacobian, fderivWithin_eq_fderiv (uniqueDiffOn_halfSpace 2 _ (torusChart a x).2)
   (cd.differentiableAt (by simp)),
   (((hasFDerivAt_id _).add_const c).congr_of_eventuallyEq ev).fderiv]
 exact LinearMap.toMatrix'_id
private noncomputable def s5_dom : Set s5_V := { u | u 0 ∈ Ico 0 1 ∧ u 1 ∈ Ico 0 1 }
private lemma s5_dm : MeasurableSet s5_dom :=
 (measurableSet_Ico.preimage (measurable_pi_apply 0)).inter
   (measurableSet_Ico.preimage (measurable_pi_apply 1))
private lemma s5_dv : volume s5_dom = 1 := by
 rw [show s5_dom = Set.univ.pi fun _ : Fin 2 => Ico (0 : ℝ) 1 by
   ext; simp [s5_dom, Fin.forall_fin_two], volume_pi_Ico]; simp
private lemma s5_ds : s5_dom ⊆ Set.univ.pi fun _ : Fin 2 => Icc (0 : ℝ) 1 :=
 fun _ h i _ => by fin_cases i <;> [exact Ico_subset_Icc_self h.1; exact Ico_subset_Icc_self h.2]
private lemma s5_di {E : Type*} [NormedAddCommGroup E] {g : s5_V → E} (hg : Continuous g) :
   IntegrableOn g s5_dom :=
 (hg.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set s5_ds
private noncomputable def s5_vol (L : ℝ) : Measure FlatTorus :=
 ENNReal.ofReal L • ((volume.restrict s5_dom).map torusProj)
private lemma flatTorus_vol_chart (L : ℝ) (hL : 0 < L) (e : _) (he : e ∈ range torusChart)
   (s : Set FlatTorus) (hs : MeasurableSet s) (hsub : s ⊆ e.source) :
   s5_vol L s = ∫⁻ _ in (fun y => (e y).1) '' s, ENNReal.ofReal (sqrt (s5_g L).det) ∂volume := by
 rcases he with ⟨a, rfl⟩; let V := (fun y => (torusChart a y).1) '' s
 let d : s5_V := ![-1 + a 0, a 1]
 have de : ∀ v : s5_V, v + d = ![v 0 - 1 + a 0, v 1 + a 1] := fun _ => funext fun i => by
   fin_cases i
   · dsimp [d]; ring
   · rfl
 have li : ∀ {y}, y ∈ s → torusProj ((torusChart a y).1 + d) = y := fun hy => by
   rw [de]; exact (torusChart a).left_inv (hsub hy)
 let W := (fun v => v + d) '' V
 have hV : V = { v | |v 0 - 1| < 1 / 4 ∧ |v 1| < 1 / 4 } ∩ (fun v => torusProj (v + d)) ⁻¹' s := by
   ext v; refine ⟨fun ⟨y, hy, e⟩ => e ▸ ⟨(torusChart a).map_source (hsub hy), by
     change torusProj (_ + d) ∈ s; rwa [li hy]⟩, fun ⟨hv, vs⟩ => ⟨torusProj (v + d), vs, ?_⟩⟩
   rw [de]; exact congrArg Subtype.val
     ((torusChart a).right_inv (x := ⟨v, s5_hsp (by linarith [(abs_lt.mp hv.1).1])⟩) hv)
 have mc : ∀ c : s5_V, Measurable fun u => u + c := fun _ =>
   (continuous_id.add continuous_const).measurable
 have We : W = (fun u => u + -d) ⁻¹' V := by ext; simp [W]
 have Wm : MeasurableSet W := We ▸ (hV ▸ s5_ob.measurableSet.inter
   (hs.preimage (s5_pc.comp (continuous_id.add continuous_const)).measurable)).preimage (mc _)
 have Wi : ∀ u₁ ∈ W, ∀ u₂ ∈ W, torusProj u₁ = torusProj u₂ → u₁ = u₂ := by
   rintro _ ⟨v₁, h1, rfl⟩ _ ⟨v₂, h2, rfl⟩ hp; obtain ⟨m, hm⟩ := s5_piff.mp hp
   have b1 : |v₁ 0 - 1| < 1 / 4 ∧ |v₁ 1| < 1 / 4 := (hV ▸ h1).1
   have b2 : |v₂ 0 - 1| < 1 / 4 ∧ |v₂ 1| < 1 / 4 := (hV ▸ h2).1
   refine funext fun i => ?_
   have hi : v₁ i + d i = v₂ i + d i + m i := congrFun hm i
   have m0 : m i = 0 := s5_iz (abs_lt.mpr (by
     fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at hi ⊢
     · exact ⟨by linarith [(abs_lt.mp b1.1).1, (abs_lt.mp b2.1).2],
         by linarith [(abs_lt.mp b1.1).2, (abs_lt.mp b2.1).1]⟩
     · exact ⟨by linarith [(abs_lt.mp b1.2).1, (abs_lt.mp b2.2).2],
         by linarith [(abs_lt.mp b1.2).2, (abs_lt.mp b2.2).1]⟩))
   simpa [m0] using hi
 let A : s5_Z → Set s5_V := fun m => s5_dom ∩ (fun u => u + s5_zr m) ⁻¹' W
 let B : s5_Z → Set s5_V := fun m => W ∩ (fun w => w + -s5_zr m) ⁻¹' s5_dom
 have pre : s5_dom ∩ torusProj ⁻¹' s = ⋃ m, A m := by
   ext u; simp only [A, mem_inter_iff, mem_preimage, mem_iUnion]
   exact ⟨fun ⟨hu, us⟩ => let ⟨m, hm⟩ := s5_piff.mp (li us)
     ⟨m, hu, _, ⟨_, us, rfl⟩, funext fun i => by have := congrFun hm i; dsimp at *; linarith⟩,
     fun ⟨m, hu, _, ⟨_, hy, rfl⟩, uv⟩ =>
       ⟨hu, by rw [← s5_pint u m, ← uv]; exact (li hy).symm ▸ hy⟩⟩
 have Wp : W = ⋃ m, B m := by
   ext w; simp only [B, ← sub_eq_add_neg, mem_iUnion, mem_inter_iff, mem_preimage]
   have fl : ∀ t : ℝ, t - Int.floor t ∈ Ico (0 : ℝ) 1 :=
     fun t => ⟨sub_nonneg.mpr (Int.floor_le t), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)⟩
   exact ⟨fun hw => ⟨fun i => Int.floor (w i), hw, fl _, fl _⟩, fun ⟨_, hw, _⟩ => hw⟩
 have bm : ∀ {m : s5_Z} {w : s5_V}, w ∈ B m → ∀ i, w i - m i ∈ Ico (0 : ℝ) 1 := fun h i => by
   fin_cases i <;> [simpa [sub_eq_add_neg] using h.2.1; simpa [sub_eq_add_neg] using h.2.2]
 have ve : volume (s5_dom ∩ torusProj ⁻¹' s) = volume V := by
   rw [pre, measure_iUnion (f := A) (fun m₁ m₂ ne => disjoint_left.mpr fun u h1 h2 =>
       ne (funext fun i => Int.cast_injective (add_left_cancel (a := u i)
         (congrFun (Wi _ h1.2 _ h2.2 (by simp [s5_pint])) i)))) (fun _ => s5_dm.inter
         (Wm.preimage (mc _))), tsum_congr fun m => by
       rw [show A m = (fun w => w + s5_zr m) ⁻¹' B m by ext; simp [A, B, and_comm],
         measure_preimage_add_right],
     ← measure_iUnion (f := B) (fun m₁ m₂ ne => disjoint_left.mpr fun w h1 h2 =>
       ne (funext fun i => sub_eq_zero.mp (s5_iz (by
         push_cast; exact abs_lt.mpr
           ⟨by linarith [(bm h1 i).2, (bm h2 i).1], by linarith [(bm h1 i).1, (bm h2 i).2]⟩))))
       (fun _ => Wm.inter (s5_dm.preimage (mc _))), ← Wp, We, measure_preimage_add_right]
 rw [setLIntegral_const, show sqrt ((diagonal ![1, L ^ 2] : s5_MR).det) = L by
   simp [det_diagonal, Fin.prod_univ_two, sqrt_sq hL.le]]
 simp [s5_vol, Measure.map_apply s5_pc.measurable hs,
   Measure.restrict_apply (hs.preimage s5_pc.measurable), inter_comm (torusProj ⁻¹' s), ve, V]
private lemma s5_pd {L : ℝ} (hL : 0 < L) : (s5_g L).PosDef :=
 Matrix.PosDef.diagonal fun i => by fin_cases i <;> dsimp <;> positivity
private lemma s5_tr (e₁ : _) (h₁ : e₁ ∈ range torusChart) (e₂ : _) (h₂ : e₂ ∈ range torusChart)
   (x : _) (hx : x ∈ e₁.source ∩ e₂.source) :
   ContDiffWithinAt ℝ (⊤ : ℕ∞) (chartRep e₁ e₂ id) (HalfSpace 2) (e₁ x).1 ∧
     0 < (localJacobian e₁ e₂ id x).det :=
 let ⟨a, b⟩ := torusChart_transition h₁ h₂ hx; ⟨a, by simp [b]⟩
private lemma s5_mc (L : ℝ) (e₁ : _) (h₁ : e₁ ∈ range torusChart) (e₂ : _)
   (h₂ : e₂ ∈ range torusChart) (x : _) (hx : x ∈ e₁.source ∩ e₂.source) :
   s5_g L = (localJacobian e₁ e₂ id x).transpose * s5_g L * localJacobian e₁ e₂ id x := by
 simp [(torusChart_transition h₁ h₂ hx).2]
private noncomputable def flatTorusRiemannian (L : ℝ) (hL : 0 < L) :
   OrientedRiemannianStructure 2 FlatTorus where
 charts := Set.range torusChart
 cover := s5_cov
 smooth_transition := s5_tr
 metric _ _ := Matrix.diagonal ![1, L ^ 2]
 metric_posDef _ _ _ _ := s5_pd hL
 metric_smooth _ _ _ _ := contDiffOn_const
 metric_compat := s5_mc L
 vol := s5_vol L
 vol_chart := flatTorus_vol_chart L hL
private lemma isClosedManifold_flatTorus {L : ℝ} (hL : 0 < L) :
   IsClosedManifold (flatTorusRiemannian L hL) := by
 rintro _ ⟨a, rfl⟩ x hx i hi; fin_cases i
 · have h : |(torusChart a x).1 0 - 1| < 1 / 4 := ((torusChart a).map_source hx).1
   change (0 : ℝ) < (torusChart a x).1 0; linarith [(abs_lt.mp h).1]
 · exact absurd hi one_ne_zero
private noncomputable abbrev s5_R (L : ℝ) (hL : 0 < L) := flatTorusRiemannian L hL
private lemma s5_vr {L : ℝ} (hL : 0 < L) : (s5_R L hL).vol.real univ = L := by
 simp [flatTorusRiemannian, s5_vol, Measure.real,
   Measure.map_apply s5_pc.measurable MeasurableSet.univ, s5_dv, ENNReal.toReal_ofReal hL.le]
private lemma s5_lu {S : Set ℝ} (hS : IsPreconnected S) {t₀ : ℝ} (ht₀ : t₀ ∈ S) {g₁ g₂ : ℝ → ℝ}
   (h1 : ContinuousOn g₁ S) (h2 : ContinuousOn g₂ S) (h0 : g₁ t₀ = g₂ t₀)
   (hp : ∀ t ∈ S, s5_cp (g₁ t) = s5_cp (g₂ t)) : EqOn g₁ g₂ S := fun t ht => by
 by_contra ne; obtain ⟨m, hm⟩ := s5_cpe.mp (hp t ht)
 have m1 : (1 : ℝ) ≤ |g₁ t - g₂ t| := by
   rw [show g₁ t - g₂ t = m by linarith]
   exact_mod_cast Int.one_le_abs fun h => ne (by simp [hm, h])
 obtain ⟨r, hr, rv⟩ := hS.intermediate_value₂ ht₀ ht
   (continuous_abs.comp_continuousOn (h1.sub h2)) continuousOn_const
   (show |g₁ t₀ - g₂ t₀| ≤ 1 / 2 by simp [h0]) (show (1 / 2 : ℝ) ≤ |g₁ t - g₂ t| by linarith)
 have rv' : |g₁ r - g₂ r| = 1 / 2 := rv
 rw [s5_cpcl (hp r hr) (by linarith), sub_self, abs_zero] at rv'; norm_num at rv'
private lemma s5_tlu0 {F₁ F₂ : s5_V → s5_V} (c₁ : Continuous F₁) (c₂ : Continuous F₂)
   (hp : ∀ u, torusProj (F₁ u) = torusProj (F₂ u)) : ∃ k, ∀ u, F₁ u = F₂ u + s5_zr k := by
 obtain ⟨k, hk⟩ := s5_piff.mp (hp 0); refine ⟨k, fun u => funext fun i => ?_⟩
 simpa using s5_lu isPreconnected_univ (mem_univ (0 : ℝ)) (g₁ := fun t : ℝ => F₁ (t • u) i)
   (g₂ := fun t : ℝ => F₂ (t • u) i + k i) (by fun_prop) (by fun_prop)
   (by simpa using congrFun hk i) (fun t _ => by
     rw [s5_cpi]; fin_cases i <;> [exact congrArg Prod.fst (hp _); exact congrArg Prod.snd (hp _)])
   (mem_univ (1 : ℝ))
private lemma s5_ad {a : ℝ} {z : UnitSphere 1} (hd : dist z (s5_cp a) < 1) : z ∈ s5_arc a := by
 have h0 : |z.1 0 - (s5_cp a).1 0| < 1 := (norm_le_pi_norm (z.1 - (s5_cp a).1) 0).trans_lt hd
 have h1 : |z.1 1 - (s5_cp a).1 1| < 1 := (norm_le_pi_norm (z.1 - (s5_cp a).1) 1).trans_lt hd
 have : z.1 0 ^ 2 + z.1 1 ^ 2 = 1 := by simpa [Fin.sum_univ_two] using z.2
 have : (s5_cp a).1 0 ^ 2 + (s5_cp a).1 1 ^ 2 = 1 := by simpa [Fin.sum_univ_two] using (s5_cp a).2
 change 0 < z.1 0 * (s5_cp a).1 0 + z.1 1 * (s5_cp a).1 1; nlinarith [abs_lt.mp h0, abs_lt.mp h1]
private lemma s5_clI {γ : ℝ → UnitSphere 1} (hγ : Continuous γ) (y₀ : ℝ) (hy : s5_cp y₀ = γ 0)
   {R : ℝ} (hR : 0 < R) :
   ∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 R) ∧ g 0 = y₀ ∧ ∀ t ∈ Icc 0 R, s5_cp (g t) = γ t := by
 obtain ⟨δ, hδ, cl⟩ := Metric.uniformContinuousOn_iff.mp
   (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 R) hγ.continuousOn) 1 zero_lt_one
 obtain ⟨N, hN⟩ := exists_nat_gt (R / δ); have Np : 0 < (N : ℝ) := (div_pos hR hδ).trans hN
 have st : R / N < δ := (div_lt_iff₀ Np).mpr (by linarith [(div_lt_iff₀ hδ).mp hN])
 have hi : ∀ k ≤ N, ∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 (k * R / N)) ∧ g 0 = y₀ ∧
     ∀ t ∈ Icc 0 (k * R / N), s5_cp (g t) = γ t := fun k => by
   induction k with
   | zero => exact fun _ => ⟨fun _ => y₀, continuousOn_const, rfl,
       fun t ht => by simpa [show t = 0 by simpa using ht] using hy⟩
   | succ k ih =>
     intro hk; obtain ⟨g, gc, g0, gp⟩ := ih (Nat.le_of_succ_le hk)
     set a := (k : ℝ) * R / N; set b := ((k + 1 : ℕ) : ℝ) * R / N; have ha : 0 ≤ a := by positivity
     have ab : a ≤ b := div_le_div_of_nonneg_right
       (mul_le_mul_of_nonneg_right (by exact_mod_cast k.le_succ) hR.le) Np.le
     have bR : b ≤ R := (div_le_iff₀ Np).mpr
       (by simpa [mul_comm] using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hR.le)
     have ak : s5_cp (g a) = γ a := gp a ⟨ha, le_rfl⟩
     refine ⟨fun t => if t ≤ a then g t else s5_ai (g a) (γ t), ?_, by simp [ha, g0], ?_⟩
     · rw [← Icc_union_Icc_eq_Icc ha ab]
       refine ContinuousOn.union_of_isClosed (gc.congr fun _ h => if_pos h.2)
         (((s5_aic (g a)).comp hγ).continuousOn.congr fun t ht => ?_) isClosed_Icc isClosed_Icc
       split_ifs with h
       · change g t = s5_ai (g a) (γ t)
         rw [le_antisymm h ht.1, ← ak, (s5_arinv _ _ (by norm_num)).2]
       · rfl
     · intro t ht; dsimp only []; split_ifs with h
       · exact gp t ⟨ht.1, h⟩
       · refine (s5_ainv _ (s5_ad ?_)).1; rw [ak]
         refine cl t ⟨ht.1, ht.2.trans bR⟩ a ⟨ha, ab.trans bR⟩ ?_
         rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
         linarith [ht.2, show b - a = R / N by dsimp [a, b]; push_cast; ring]
 simpa [mul_div_cancel_left₀ R Np.ne'] using hi N le_rfl
private lemma s5_cl {γ : ℝ → UnitSphere 1} (hγ : Continuous γ) (y₀ : ℝ) (hy : s5_cp y₀ = γ 0) :
   ∃ g : ℝ → ℝ, Continuous g ∧ g 0 = y₀ ∧ ∀ t, s5_cp (g t) = γ t := by
 have hr : ∀ η : ℝ → UnitSphere 1, Continuous η → s5_cp y₀ = η 0 →
     ∃ g : ℝ → ℝ, ContinuousOn g (Ici 0) ∧ g 0 = y₀ ∧ ∀ t ≥ 0, s5_cp (g t) = η t := by
   intro η hη h0
   choose fn fc f0 fp using fun n : ℕ => s5_clI hη y₀ h0 (show (0 : ℝ) < (n + 1 : ℕ) by positivity)
   have ag : ∀ {m n : ℕ} {t}, m ≤ n → t ∈ Icc 0 ((m + 1 : ℕ) : ℝ) → fn n t = fn m t :=
     fun {m n _} mn ht => by
       have hs : Icc 0 ((m + 1 : ℕ) : ℝ) ⊆ Icc 0 ((n + 1 : ℕ) : ℝ) :=
         Icc_subset_Icc_right (by exact_mod_cast Nat.add_le_add_right mn 1)
       exact s5_lu isPreconnected_Icc ⟨le_rfl, by positivity⟩ ((fc n).mono hs) (fc m)
         ((f0 n).trans (f0 m).symm) (fun s h => (fp n s (hs h)).trans (fp m s h).symm) ht
   refine ⟨fun t => fn (Nat.floor t) t, fun t (ht : 0 ≤ t) => ?_, by simp [f0 0],
     fun t ht => fp _ t ⟨ht, by exact_mod_cast (Nat.lt_floor_add_one t).le⟩⟩
   have hb : t < ((Nat.floor t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one t
   refine (((fc (Nat.floor t)).congr fun s hs => ?_) t ⟨ht, hb.le⟩).mono_of_mem_nhdsWithin
     (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds hb)))
   exact (le_total (Nat.floor s) (Nat.floor t)).elim
     (fun h => (ag h ⟨hs.1, by exact_mod_cast (Nat.lt_floor_add_one s).le⟩).symm) fun h => ag h hs
 obtain ⟨gp, pc, p0, pp⟩ := hr γ hγ hy
 obtain ⟨gn, nc, n0, np⟩ := hr (fun t => γ (-t)) (hγ.comp continuous_neg) (by simpa using hy)
 have mn : MapsTo (fun t : ℝ => -t) (Iic 0) (Ici 0) := fun _ h =>
   mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp h))
 refine ⟨fun t => if 0 ≤ t then gp t else gn (-t), ?_, by simp [p0], fun t => ?_⟩
 · rw [← continuousOn_univ, ← Iic_union_Ici (a := (0 : ℝ))]
   refine ContinuousOn.union_of_isClosed ((nc.comp continuous_neg.continuousOn mn).congr
     fun t ht => ?_) (pc.congr fun _ h => if_pos h) isClosed_Iic isClosed_Ici
   by_cases h : 0 ≤ t <;> [simp [le_antisymm ht h, p0, n0]; exact if_neg h]
 · by_cases h : 0 ≤ t <;> [simpa [h] using pp t h; simpa [h] using np (-t) (by linarith)]
private lemma s5_cmv (M : s5_MZ) (m : s5_Z) : (s5_mr M).mulVec (s5_zr m) = s5_zr (M.mulVec m) :=
 funext fun _ => by simp [s5_zr, mulVec, dotProduct, Fin.sum_univ_two]
private lemma s5_tl {f : FlatTorus → FlatTorus} (hf : Continuous f) :
   ∃ (M : s5_MZ) (F : s5_V → s5_V), Continuous F ∧ (∀ u, torusProj (F u) = f (torusProj u)) ∧
     ∀ u m, F (u + s5_zr m) = F u + (s5_mr M).mulVec (s5_zr m) := by
 have hc : ∀ γ : FlatTorus → UnitSphere 1, Continuous γ →
     ∃ G : s5_V → ℝ, Continuous G ∧ ∀ u, s5_cp (G u) = γ (torusProj u) := fun γ hγ => by
   obtain ⟨y₀, hy⟩ := s5_cps (γ (torusProj 0))
   have γc : Continuous fun p : ℝ × ℝ => γ (torusProj ![p.1, p.2]) :=
     hγ.comp (s5_pc.comp (continuous_pi fun i => by fin_cases i <;> dsimp <;> fun_prop))
   obtain ⟨α, αc, -, αp⟩ := s5_cl (γc.comp (continuous_id.prodMk (continuous_const (y := 0)))) y₀
     (by simpa [show (![(0 : ℝ), 0] : s5_V) = 0 by ext i; fin_cases i <;> rfl] using hy)
   choose gv vc v0 vp using fun s =>
     s5_cl (γc.comp (continuous_const.prodMk continuous_id)) (α s) (αp s)
   let G : s5_V → ℝ := fun u => gv (u 0) (u 1)
   have Gp : ∀ u, s5_cp (G u) = γ (torusProj u) := fun u => by
     simpa [G, show (![u 0, u 1] : s5_V) = u by ext i; fin_cases i <;> rfl] using vp (u 0) (u 1)
   refine ⟨G, continuous_iff_continuousAt.mpr fun u₀ => ?_, Gp⟩
   set s₀ := u₀ 0; set t₀ := u₀ 1; set R := |t₀| + 1
   obtain ⟨δ₁, hδ₁, cl⟩ := Metric.uniformContinuousOn_iff.mp
     (((isCompact_Icc (a := s₀ - 1) (b := s₀ + 1)).prod
       (isCompact_Icc (a := -R) (b := R))).uniformContinuousOn_of_continuous γc.continuousOn) 1
     zero_lt_one
   obtain ⟨δ₂, hδ₂, αd⟩ := Metric.continuousAt_iff.mp αc.continuousAt (1 / 2) (by norm_num)
   set δ := min (1 / 2) (min (δ₁ / 2) (δ₂ / 2)); have hδ : 0 < δ := by positivity
   have cv : ∀ s, |s - s₀| < δ → ∀ t ∈ Icc (-R) R, |gv s t - gv s₀ t| < 1 / 4 := by
     intro s hs t ht; have d0 : δ ≤ 1 / 2 := min_le_left _ _
     have d1 : δ ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
     have d2 : δ ≤ δ₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
     have sm : s ∈ Icc (s₀ - 1) (s₀ + 1) :=
       ⟨by linarith [(abs_lt.mp hs).1], by linarith [(abs_lt.mp hs).2]⟩
     have src : ∀ τ ∈ Icc (-R) R, γ (torusProj ![s, τ]) ∈ s5_arc (gv s₀ τ) := fun τ hτ => s5_ad (by
       rw [vp s₀ τ]; refine cl (s, τ) ⟨sm, hτ⟩ (s₀, τ) ⟨⟨by linarith, by linarith⟩, hτ⟩ ?_
       rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]; linarith)
     have r0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith [abs_nonneg t₀], by positivity⟩
     have ac := s5_ai2c (vc s₀) (γc.comp (continuous_const (y := s).prodMk continuous_id))
     have αs : |α s - α s₀| < 1 / 2 := by
       simpa [Real.dist_eq] using αd (by rw [Real.dist_eq]; linarith)
     have a0 := s5_cpcl ((s5_ainv _ (src 0 r0)).1.trans (vp s 0).symm)
       ((abs_sub_le _ (gv s₀ 0) _).trans_lt (by
         have := (s5_ainv _ (src 0 r0)).2; rw [abs_sub_comm (gv s₀ 0), v0 s, v0 s₀] at *
         linarith))
     exact s5_lu isPreconnected_Icc r0 ac.continuousOn (vc s).continuousOn a0
       (fun τ hτ => (s5_ainv _ (src τ hτ)).1.trans (vp s τ).symm) ht ▸ (s5_ainv _ (src t ht)).2
   have nb := (((s5_oa (continuous_apply 0) s₀ δ).inter (s5_oa (continuous_apply 1) t₀ 1)).inter
     ((s5_oarc (hγ.comp s5_pc) (G u₀)).inter
       (s5_oa ((vc s₀).comp (continuous_apply 1)) (gv s₀ t₀) (1 / 4)))).mem_nhds (x := u₀)
     ⟨⟨by simp [s₀, hδ], by simp [t₀]⟩,
       show γ (torusProj u₀) ∈ s5_arc (G u₀) from Gp u₀ ▸ (s5_arinv _ _ (by simp)).1, by simp [t₀]⟩
   refine ((s5_aic (G u₀)).comp (hγ.comp s5_pc)).continuousAt.congr_of_eventuallyEq
     (eventually_of_mem nb fun u ⟨⟨h0, h1⟩, src, vt⟩ =>
       s5_cpcl ((Gp u).trans (s5_ainv _ src).1.symm) ?_)
   have h1' : |u 1 - t₀| < 1 := h1
   have e1 := cv (u 0) h0 (u 1) ⟨by linarith [(abs_lt.mp h1').1, neg_abs_le t₀],
     by linarith [(abs_lt.mp h1').2, le_abs_self t₀]⟩
   have vt' : |gv s₀ (u 1) - gv s₀ t₀| < 1 / 4 := vt
   have as : |s5_ai (G u₀) (γ (torusProj u)) - G u₀| < 1 / 4 := (s5_ainv (G u₀) src).2
   exact (abs_sub_le (G u) (G u₀) _).trans_lt (by
     rw [abs_sub_comm (G u₀)]; dsimp only [G, s₀, t₀, Function.comp_apply] at as ⊢
     linarith [abs_sub_le (gv (u 0) (u 1)) (gv s₀ (u 1)) (gv s₀ t₀)])
 obtain ⟨F₀, c0, p0⟩ := hc (Prod.fst ∘ f) (continuous_fst.comp hf)
 obtain ⟨F₁, c1, p1⟩ := hc (Prod.snd ∘ f) (continuous_snd.comp hf)
 let F : s5_V → s5_V := fun u => ![F₀ u, F₁ u]
 have Fc : Continuous F := continuous_pi fun i => by fin_cases i <;> dsimp [F] <;> assumption
 have Fp : ∀ u, torusProj (F u) = f (torusProj u) := fun u => Prod.ext (p0 u) (p1 u)
 choose A hA using fun m : s5_Z => s5_tlu0 (Fc.comp (continuous_id.add continuous_const)) Fc
   fun u => (Fp _).trans ((congrArg f (s5_pint u m)).trans (Fp u).symm)
 dsimp only [Function.comp_apply, Pi.add_apply, id_eq] at hA
 let fA : s5_Z →+ s5_Z := AddMonoidHom.mk' A fun m n => funext fun i => by
   have h := congrFun (hA (m + n) 0) i
   rw [show (0 + s5_zr (m + n)) = (0 + s5_zr m) + s5_zr n by ext; simp [s5_zr], hA n, hA m] at h
   exact_mod_cast (by dsimp at h; push_cast; linarith : (A (m + n) i : ℝ) = (A m i + A n i : ℤ))
 refine ⟨Matrix.of fun i j => fA (Pi.single j 1) i, F, Fc, Fp, fun u m => ?_⟩
 rw [hA, s5_cmv]; congr 2
 conv_lhs => rw [show m = m 0 • Pi.single 0 1 + m 1 • Pi.single 1 1 by ext j; fin_cases j <;> simp]
 change fA _ = _; rw [map_add, map_zsmul, map_zsmul]
 ext i; simp [mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
private lemma s5_tlu {f : FlatTorus → FlatTorus} {M₁ M₂ : s5_MZ} {F₁ F₂ : s5_V → s5_V}
   (c₁ : Continuous F₁) (c₂ : Continuous F₂) (p₁ : ∀ u, torusProj (F₁ u) = f (torusProj u))
   (p₂ : ∀ u, torusProj (F₂ u) = f (torusProj u))
   (e₁ : ∀ u m, F₁ (u + s5_zr m) = F₁ u + (s5_mr M₁).mulVec (s5_zr m))
   (e₂ : ∀ u m, F₂ (u + s5_zr m) = F₂ u + (s5_mr M₂).mulVec (s5_zr m)) : M₁ = M₂ := by
 obtain ⟨k, hd⟩ := s5_tlu0 c₁ c₂ fun u => (p₁ u).trans (p₂ u).symm; ext i j
 have h1 := congrFun (e₁ 0 (Pi.single j 1)) i; have h2 := congrFun (e₂ 0 (Pi.single j 1)) i
 rw [hd, hd, s5_cmv] at h1; rw [s5_cmv] at h2
 simp only [s5_zr, Pi.add_apply, mulVec_single_one, col_apply] at h1 h2
 exact_mod_cast (by linarith : (M₁ i j : ℝ) = M₂ i j)
end

/-- Induced lattice endomorphism `M_f ∈ M_2(ℤ)` on `π_1(T^2) ≅ ℤ^2` of a continuous self-map
`f : FlatTorus → FlatTorus` (zero if `f` is not continuous). -/
noncomputable def torusLinearMap (f : FlatTorus → FlatTorus) : Matrix (Fin 2) (Fin 2) ℤ :=
  @dite _ (∃ M : Matrix (Fin 2) (Fin 2) ℤ, ∃ F : (Fin 2 → ℝ) → (Fin 2 → ℝ), Continuous F ∧
      (∀ u : Fin 2 → ℝ, torusProj (F u) = f (torusProj u)) ∧
      ∀ (u : Fin 2 → ℝ) (m : Fin 2 → ℤ),
        F (u + fun i => (m i : ℝ)) =
          F u + (M.map (Int.cast : ℤ → ℝ)).mulVec (fun i => (m i : ℝ)))
    (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => 0)

/-- Topological Brouwer degree `deg(f) = det(M_f) ∈ ℤ` of a continuous map
`f : FlatTorus → FlatTorus`. -/
noncomputable def torusDegree (f : FlatTorus → FlatTorus) : ℤ :=
  (torusLinearMap f).det

/-- Smooth flat-torus endomorphism descending from the linear map `u ↦ M u` on `ℝ^2` for an
integer matrix `M ∈ M_2(ℤ)`. -/
noncomputable def torusMapOfMatrix (M : Matrix (Fin 2) (Fin 2) ℤ) (x : FlatTorus) : FlatTorus :=
  @dite _ (∃ u : Fin 2 → ℝ, torusProj u = x) (Classical.propDecidable _)
    (fun h => torusProj ((M.map (Int.cast : ℤ → ℝ)).mulVec (Classical.choose h))) (fun _ => x)

/-- Pell numerator-denominator sequence `(p_k, q_k)` solving `p_k^2 - 2 q_k^2 = (-1)^k`, defined
by `(p_0, q_0) = (1, 0)` and `(p_{k+1}, q_{k+1}) = (p_k + 2 q_k, p_k + q_k)`. -/
def pellPair : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 => ((pellPair k).1 + 2 * (pellPair k).2, (pellPair k).1 + (pellPair k).2)

/-- Explicit Pell covering immersions `f_k : T^2 → T^2` descending from `diag(p_k, q_k) ∈ M_2(ℤ)`,
of degree `p_k q_k` and exact conformal `L^p` energy `((√2 - 1)^k / √2)^p` from `T(1)` to
`T(√2)`. -/
noncomputable def pellCovering (k : ℕ) : FlatTorus → FlatTorus :=
  torusMapOfMatrix (Matrix.diagonal ![((pellPair k).1 : ℤ), ((pellPair k).2 : ℤ)])

section
open Real Set Matrix MeasureTheory Filter
private lemma s5_lms {f : FlatTorus → FlatTorus} (hf : Continuous f) :
   ∃ F : s5_V → s5_V, Continuous F ∧ (∀ u, torusProj (F u) = f (torusProj u)) ∧
     ∀ u m, F (u + s5_zr m) = F u + (s5_mr (torusLinearMap f)).mulVec (s5_zr m) := by
 have h := s5_tl hf; rw [show torusLinearMap f = Classical.choose h from dif_pos h]
 exact Classical.choose_spec h
private lemma s5_lme {f : FlatTorus → FlatTorus} (hf : Continuous f) {M : s5_MZ} {F : s5_V → s5_V}
   (hc : Continuous F) (hp : ∀ u, torusProj (F u) = f (torusProj u))
   (he : ∀ u m, F (u + s5_zr m) = F u + (s5_mr M).mulVec (s5_zr m)) : torusLinearMap f = M :=
 let ⟨_, c0, p0, e0⟩ := s5_lms hf; s5_tlu c0 hc p0 hp e0 he
private lemma s5_lmc {f g : FlatTorus → FlatTorus} (hf : Continuous f) (hg : Continuous g) :
   torusLinearMap (g ∘ f) = torusLinearMap g * torusLinearMap f := by
 obtain ⟨F, Fc, Fp, Fe⟩ := s5_lms hf; obtain ⟨G, Gc, Gp, Ge⟩ := s5_lms hg
 refine s5_lme (hg.comp hf) (Gc.comp Fc) (fun u => (Gp (F u)).trans (congrArg g (Fp u)))
   fun u m => ?_
 change G (F (u + _)) = _; rw [Fe, s5_cmv, Ge]; congr 1; ext i
 simp only [s5_zr, s5_mr, mulVec, dotProduct, mul_apply, map_apply, Fin.sum_univ_two, Int.cast_add,
   Int.cast_mul]; ring
private lemma s5_mp (M : s5_MZ) (u : s5_V) :
   torusMapOfMatrix M (torusProj u) = torusProj ((s5_mr M).mulVec u) := by
 have h : ∃ w, torusProj w = torusProj u := ⟨u, rfl⟩; dsimp only [torusMapOfMatrix]; rw [dif_pos h]
 obtain ⟨m, hm⟩ := s5_piff.mp (Classical.choose_spec h); rw [hm, mulVec_add, s5_cmv, s5_pint]
private lemma s5_mcont (M : s5_MZ) : Continuous (torusMapOfMatrix M) :=
 s5_pcont (s5_pc.comp (s5_mvc M)) (s5_mp M)
private lemma s5_lmm (M : s5_MZ) : torusLinearMap (torusMapOfMatrix M) = M :=
 s5_lme (s5_mcont M) (s5_mvc M) (fun u => (s5_mp M u).symm) fun _ _ => mulVec_add _ _ _
private lemma s5_mimm {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (M : s5_MZ) (hd : M.det ≠ 0) :
   IsSmoothImmersion (s5_R L₁ hL₁) (s5_R L₂ hL₂) (torusMapOfMatrix M) ∧
   ∀ x, ∀ e₁ ∈ (s5_R L₁ hL₁).charts, x ∈ e₁.source →
     ∀ e₂ ∈ (s5_R L₂ hL₂).charts, torusMapOfMatrix M x ∈ e₂.source →
       localJacobian e₁ e₂ (torusMapOfMatrix M) x = s5_mr M := by
 let LM := (toLin' (s5_mr M)).toContinuousLinearMap
 have hj : ∀ x a b, x ∈ (torusChart a).source → torusMapOfMatrix M x ∈ (torusChart b).source →
     ContDiffAt ℝ (⊤ : ℕ∞) (chartRep (torusChart a) (torusChart b) (torusMapOfMatrix M))
       (torusChart a x).1 ∧ fderivWithin ℝ (chartRep (torusChart a) (torusChart b)
         (torusMapOfMatrix M)) (HalfSpace 2) (torusChart a x).1 = LM := fun x a b h1 h2 => by
   obtain ⟨c, ev⟩ := s5_cev M (s5_mp M) a b h1 h2
   have cd : ContDiffAt ℝ (⊤ : ℕ∞) _ _ :=
     (LM.contDiff.contDiffAt.add contDiffAt_const).congr_of_eventuallyEq ev
   exact ⟨cd, (fderivWithin_eq_fderiv (uniqueDiffOn_halfSpace 2 _ (torusChart a x).2)
     (cd.differentiableAt (by simp))).trans
     ((LM.hasFDerivAt.add_const c).congr_of_eventuallyEq ev).fderiv⟩
 have md : (s5_mr M).det ≠ 0 := by
   rw [show (s5_mr M).det = M.det by simp [det_fin_two]]; exact_mod_cast hd
 have inj : Function.Injective LM := fun u v h => sub_eq_zero.mp (by
   have h0 := congrArg (s5_mr M)⁻¹.mulVec (show (s5_mr M).mulVec (u - v) = 0 by
     rw [mulVec_sub, show (s5_mr M).mulVec u = (s5_mr M).mulVec v from h, sub_self])
   rwa [mulVec_mulVec, (s5_mr M).nonsing_inv_mul (isUnit_iff_ne_zero.mpr md), one_mulVec,
     mulVec_zero] at h0)
 refine ⟨⟨s5_mcont M, ?_⟩, ?_⟩ <;> rintro x _ ⟨a, rfl⟩ h1 _ ⟨b, rfl⟩ h2
 · exact ⟨(hj x a b h1 h2).1.contDiffWithinAt, (hj x a b h1 h2).2 ▸ inj⟩
 · rw [localJacobian, (hj x a b h1 h2).2]; exact LinearMap.toMatrix'_toLin' _
private lemma s5_moimm {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (M : s5_MZ) (hd : 0 < M.det) :
   IsOrientationPreservingImmersion (s5_R L₁ hL₁) (s5_R L₂ hL₂) (torusMapOfMatrix M) :=
 let ⟨hi, hj⟩ := s5_mimm hL₁ hL₂ M hd.ne'; ⟨hi, fun x e₁ h₁ x₁ e₂ h₂ x₂ => by
   rw [hj x e₁ h₁ x₁ e₂ h₂ x₂, show (s5_mr M).det = M.det by simp [det_fin_two]]
   exact_mod_cast hd⟩
private lemma s5_mdiff {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (M : s5_MZ) (hd : M.det = 1) :
   IsSmoothOrientedDiffeo (s5_R L₁ hL₁) (s5_R L₂ hL₂) (torusMapOfMatrix M) := by
 have li : ∀ A B : s5_MZ, A * B = 1 →
     Function.LeftInverse (torusMapOfMatrix A) (torusMapOfMatrix B) := fun A B h x => by
   obtain ⟨u, rfl⟩ := s5_ps x; rw [s5_mp, s5_mp, mulVec_mulVec, show s5_mr A * s5_mr B = 1 from
     funext fun i => funext fun j => by
       have e := congrFun (congrFun h i) j; simp only [mul_apply, map_apply, one_apply,
         Fin.sum_univ_two] at e ⊢; fin_cases i <;> fin_cases j <;> exact_mod_cast e, one_mulVec]
 exact ⟨torusMapOfMatrix M.adjugate, li _ _ (by simp [adjugate_mul, hd]),
   li _ _ (by simp [mul_adjugate, hd]), s5_moimm hL₁ hL₂ M (by omega),
   s5_moimm hL₂ hL₁ _ (by simp [det_adjugate, hd])⟩
private lemma s5_pdc (j : Fin 2) {g : s5_V → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
   ContDiff ℝ (⊤ : ℕ∞) fun u => fderiv ℝ g u (Pi.single j 1) :=
 (ContinuousLinearMap.apply ℝ ℝ (Pi.single (M := fun _ : Fin 2 => ℝ) j 1)).contDiff.comp
   (hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
private lemma s5_jma {F : s5_V → s5_V} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (u : s5_V) (i j : Fin 2) :
   s5_jm F u i j = fderiv ℝ (fun w => F w i) u (Pi.single j 1) := by
 let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i
 have hd : HasFDerivAt (fun w => F w i) (p.comp (fderiv ℝ F u)) u :=
   p.hasFDerivAt.comp u (hF.differentiable (by simp) u).hasFDerivAt
 rw [hd.fderiv]; simp [p, s5_jm, LinearMap.toMatrix'_apply]
private lemma s5_dfc {F : s5_V → s5_V} (hF : ContDiff ℝ (⊤ : ℕ∞) F) : Continuous (s5_jm F) :=
 continuous_matrix fun i j => by
   simp_rw [s5_jma hF _ i j]; exact (s5_pdc j ((contDiff_apply ℝ ℝ i).comp hF)).continuous
private lemma torus_smooth_lift_jacobian {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
   {f : FlatTorus → FlatTorus} (hf : IsSmoothImmersion (s5_R L₁ hL₁) (s5_R L₂ hL₂) f) :
   let MR := s5_mr (torusLinearMap f)
   ∃ F : s5_V → s5_V, ContDiff ℝ (⊤ : ℕ∞) F ∧ (∀ u, torusProj (F u) = f (torusProj u)) ∧
     (∀ u m, F (u + s5_zr m) = F u + MR.mulVec (s5_zr m)) ∧
     (∀ u, ∀ e₁ ∈ (s5_R L₁ hL₁).charts, torusProj u ∈ e₁.source →
       ∀ e₂ ∈ (s5_R L₂ hL₂).charts, f (torusProj u) ∈ e₂.source →
         localJacobian e₁ e₂ f (torusProj u) = s5_jm F u) ∧
     (∀ u, (s5_jm F u).det ≠ 0) ∧ (∀ i j, (∫ u in s5_dom, s5_jm F u i j) = MR i j) ∧
     (∫ u in s5_dom, (s5_jm F u).det) = (torusDegree f : ℝ) := by
 intro MR; obtain ⟨F, Fc, Fp, Fe⟩ := s5_lms hf.1
 let d₀ : s5_V → s5_V := fun u => ![-u 0 + 1, -u 1]
 have loc : ∀ u₀, F =ᶠ[nhds u₀] fun u => chartRep (torusChart u₀) (torusChart (F u₀)) f
     (u + d₀ u₀) + ![-1 + F u₀ 0, F u₀ 1] := fun u₀ =>
   eventually_of_mem (((s5_oa (continuous_apply 0) (u₀ 0) (1 / 4)).inter
     ((s5_oa (continuous_apply 1) (u₀ 1) (1 / 4)).inter
       ((s5_oa ((continuous_apply 0).comp Fc) (F u₀ 0) (1 / 4)).inter
         (s5_oa ((continuous_apply 1).comp Fc) (F u₀ 1) (1 / 4))))).mem_nhds (by simp))
     fun u ⟨u0, _, f0, f1⟩ => by
       have u0' : |u 0 - u₀ 0| < 1 / 4 := u0
       have vs := s5_hsp (v := u + d₀ u₀) (by dsimp [d₀]; linarith [(abs_lt.mp u0').1])
       have r0 := s5_arinv (F u₀ 0) (F u 0) f0; have r1 := s5_arinv (F u₀ 1) (F u 1) f1
       dsimp only []; simp only [chartRep, dif_pos vs]
       rw [show (torusChart (F u₀) (f ((torusChart u₀).symm ⟨u + d₀ u₀, vs⟩))).1 =
           ![F u 0 - F u₀ 0 + 1, F u 1 - F u₀ 1] by
         change (s5_cf (F u₀) (f (torusProj ![_, _]))).1 = _
         rw [show (![(u + d₀ u₀) 0 - 1 + u₀ 0, (u + d₀ u₀) 1 + u₀ 1] : s5_V) = u by
           ext i; fin_cases i <;> dsimp [d₀] <;> ring, ← Fp u, s5_cv _ ⟨r0.1, r1.1⟩, s5_peq]
         simp [r0.2, r1.2]]
       ext i; fin_cases i <;> dsimp <;> ring
 have rcd : ∀ u₀, ContDiffAt ℝ (⊤ : ℕ∞) (chartRep (torusChart u₀) (torusChart (F u₀)) f)
     ![1, 0] := fun u₀ => let ⟨h1, hv⟩ := s5_cs u₀
   hv ▸ (hf.2 _ _ ⟨u₀, rfl⟩ h1 _ ⟨F u₀, rfl⟩ (Fp u₀ ▸ (s5_cs (F u₀)).1)).1.contDiffAt
     (hv.symm ▸ halfSpace_mem_nhds fun i hi => by
       fin_cases i <;> [exact zero_lt_one; exact absurd hi one_ne_zero])
 have φ0 : ∀ u, u + d₀ u = ![1, 0] := fun _ => by ext i; fin_cases i <;> simp [d₀]
 have Fs : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_iff_contDiffAt.mpr fun u₀ =>
   ((((φ0 u₀).symm ▸ rcd u₀).comp u₀ (contDiffAt_id.add contDiffAt_const)).add
     contDiffAt_const).congr_of_eventuallyEq (loc u₀)
 have js : ∀ u₀, localJacobian (torusChart u₀) (torusChart (F u₀)) f (torusProj u₀) =
     s5_jm F u₀ := fun u₀ => by
   let rp := chartRep (torusChart u₀) (torusChart (F u₀)) f
   have hd := (rcd u₀).differentiableAt (by simp); have hv := (s5_cs u₀).2
   have hd' : HasFDerivAt rp (fderiv ℝ rp ![1, 0]) (u₀ + d₀ u₀) := (φ0 u₀).symm ▸ hd.hasFDerivAt
   have hc : HasFDerivAt (fun u => rp (u + d₀ u₀)) (fderiv ℝ rp ![1, 0]) u₀ := by
     simpa using hd'.comp u₀ ((hasFDerivAt_id u₀).add_const _)
   rw [localJacobian, fderivWithin_eq_fderiv (uniqueDiffOn_halfSpace 2 _ (torusChart u₀ _).2)
     (hv.symm ▸ hd), hv, ← ((hc.add_const _).congr_of_eventuallyEq (loc u₀)).fderiv]
 have ja : ∀ u, ∀ e₁ ∈ (s5_R L₁ hL₁).charts, torusProj u ∈ e₁.source →
     ∀ e₂ ∈ (s5_R L₂ hL₂).charts, f (torusProj u) ∈ e₂.source →
       localJacobian e₁ e₂ f (torusProj u) = s5_jm F u := fun u e₁ h₁ x₁ e₂ h₂ x₂ => by
   have u1 := (s5_cs u).1; have u2 : f _ ∈ _ := Fp u ▸ (s5_cs (F u)).1
   have t1 := torusChart_transition h₁ ⟨u, rfl⟩ ⟨x₁, u1⟩
   have t2 := torusChart_transition ⟨F u, rfl⟩ h₂ ⟨u2, x₂⟩
   have c1 := localJacobian_comp e₁ (torusChart u) e₂ (f := id) (g := f) continuousAt_id x₁ u1
     (t1.1.differentiableWithinAt (by simp))
     ((hf.2 _ _ ⟨u, rfl⟩ u1 e₂ h₂ x₂).1.differentiableWithinAt (by simp))
   have c2 := localJacobian_comp (torusChart u) (torusChart (F u)) e₂ (f := f) (g := id)
     hf.1.continuousAt u1 u2 ((hf.2 _ _ ⟨u, rfl⟩ u1 _ ⟨F u, rfl⟩ u2).1.differentiableWithinAt
       (by simp)) (t2.1.differentiableWithinAt (by simp))
   simp only [Function.id_comp, Function.comp_id, id_eq] at c1 c2
   rw [c1, t1.2, Matrix.mul_one, c2, t2.2, Matrix.one_mul, js u]
 have dne : ∀ u, (s5_jm F u).det ≠ 0 := fun u h0 =>
   let ⟨v, vn, v0⟩ := exists_mulVec_eq_zero_iff.mpr (js u ▸ h0)
   vn ((hf.2 _ _ ⟨u, rfl⟩ (s5_cs u).1 _ ⟨F u, rfl⟩ (Fp u ▸ (s5_cs (F u)).1)).2
     (by simpa [localJacobian, LinearMap.toMatrix'_mulVec] using v0))
 let P : Fin 2 → Fin 2 → s5_V → ℝ := fun i j u => fderiv ℝ (fun w => F w i) u (Pi.single j 1)
 have Fi : ∀ i, ContDiff ℝ (⊤ : ℕ∞) fun w => F w i := fun i => (contDiff_apply ℝ ℝ i).comp Fs
 have Ps : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (P i j) := fun i j => s5_pdc j (Fi i)
 have Pp : ∀ i j u m, P i j (u + s5_zr m) = P i j u := fun i j u m => by
   have h1 := ((Fi i).differentiable (by simp) (u + s5_zr m)).hasFDerivAt.comp u
     ((hasFDerivAt_id u).add_const _); rw [ContinuousLinearMap.comp_id] at h1
   have h2 : HasFDerivAt (fun w => F (w + s5_zr m) i) (fderiv ℝ (fun z => F z i) u) u := by
     rw [show (fun w => F (w + s5_zr m) i) = fun w => F w i + MR.mulVec _ i from
       funext fun w => congrFun (Fe w m) i]
     exact ((Fi i).differentiable (by simp) u).hasFDerivAt.add_const _
   exact congrArg (· (Pi.single j 1)) (h1.unique h2)
 have cp2 : ∀ {g : s5_V → ℝ}, Continuous g →
     IntegrableOn (fun p : ℝ × ℝ => g ![p.1, p.2]) (Icc 0 1 ×ˢ Icc 0 1) := fun hg =>
   (hg.comp (continuous_pi fun k => by fin_cases k <;> dsimp <;> fun_prop)
     ).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
 have fb1 : ∀ {g : s5_V → ℝ}, Continuous g →
     (∫ u in s5_dom, g u) = ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, g ![s, t] := fun {g} hg => by
   have hs : s5_dom = finTwoArrowEquiv ℝ ⁻¹' (Ico 0 1 ×ˢ Ico 0 1) := by
     ext; simp [s5_dom, finTwoArrowEquiv]
   have h1 : (∫ u in s5_dom, g u) = ∫ p : ℝ × ℝ in Ico 0 1 ×ˢ Ico 0 1, g ![p.1, p.2] := by
     rw [hs, ← (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
       (MeasurableEquiv.measurableEmbedding _) (fun p : ℝ × ℝ => g ![p.1, p.2])]
     exact setIntegral_congr_fun (hs ▸ s5_dm) fun _ _ =>
       congrArg g (funext fun i => by fin_cases i <;> rfl)
   rw [h1]; change (∫ p in Ico 0 1 ×ˢ Ico 0 1, g ![p.1, p.2] ∂volume.prod volume) = _
   rw [setIntegral_prod _ ((cp2 hg).mono_set (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self))]
   simp [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
 have fb0 : ∀ {g : s5_V → ℝ}, Continuous g →
     (∫ u in s5_dom, g u) = ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, g ![s, t] := fun hg => by
   rw [fb1 hg]; simp only [intervalIntegral.integral_of_le zero_le_one]
   refine integral_integral_swap ?_; rw [Measure.prod_restrict]
   exact (cp2 hg).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
 let ins : Fin 2 → ℝ → ℝ → s5_V := fun j x r => if j = 0 then ![r, x] else ![x, r]
 have ft : ∀ j {g : s5_V → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g → ∀ x,
     (∫ r in (0 : ℝ)..1, fderiv ℝ g (ins j x r) (Pi.single j 1)) =
       g (ins j x 1) - g (ins j x 0) := fun j {g} hg x =>
   intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => g (ins j x r))
     (fun r _ => (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
       (hasDerivAt_pi.mpr fun k => by
         fin_cases j <;> fin_cases k <;> dsimp [ins]
         · exact hasDerivAt_id' r
         · simpa [Pi.single_eq_of_ne one_ne_zero] using hasDerivAt_const r x
         · simpa [Pi.single_eq_of_ne zero_ne_one] using hasDerivAt_const r x
         · exact hasDerivAt_id' r))
     (((s5_pdc j hg).continuous.comp (continuous_pi fun k => by
       fin_cases j <;> fin_cases k <;> dsimp [ins] <;> fun_prop)).intervalIntegrable 0 1)
 have ej : ∀ j x, ins j x 1 = ins j x 0 + s5_zr (Pi.single j 1) :=
   fun j _ => by ext k; fin_cases j <;> fin_cases k <;> simp [ins, s5_zr, Fin.zero_eta, Fin.mk_one]
 have pj : ∀ i j x, (∫ r in (0 : ℝ)..1, P i j (ins j x r)) = MR i j := fun i j x => by
   rw [ft j (Fi i) x, ej, congrFun (Fe _ (Pi.single j 1)) i]
   simp [MR, s5_zr, s5_cmv, col_apply]
 refine ⟨F, Fs, Fp, Fe, ja, dne, fun i j => ?_, ?_⟩
 · simp_rw [s5_jma Fs _ i j]; change (∫ u in s5_dom, P i j u) = _
   fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
   · rw [fb0 (Ps i 0).continuous]
     simp_rw [show ∀ t, (∫ s in (0 : ℝ)..1, P i 0 ![s, t]) = MR i 0 from pj i 0]
     rw [intervalIntegral.integral_const]; simp
   · rw [fb1 (Ps i 1).continuous]
     simp_rw [show ∀ s, (∫ t in (0 : ℝ)..1, P i 1 ![s, t]) = MR i 1 from pj i 1]
     rw [intervalIntegral.integral_const]; simp
 · let Q : Fin 2 → s5_V → ℝ := fun j u =>
     fderiv ℝ (fun w => F w 0 * P 1 (1 - j) w) u (Pi.single j 1)
   have dv : ∀ u, (s5_jm F u).det = Q 0 u - Q 1 u := fun u => by
     rw [det_fin_two]; simp only [s5_jma Fs]
     have ml : ∀ j, Q j u = F u 0 * fderiv ℝ (P 1 (1 - j)) u (Pi.single j 1) +
         P 1 (1 - j) u * P 0 j u := fun j =>
       congrArg (· (Pi.single j 1)) (((Fi 0).differentiable (by simp) u).hasFDerivAt.mul
         ((Ps 1 (1 - j)).differentiable (by simp) u).hasFDerivAt).fderiv
     have hp : ∀ a b, fderiv ℝ (P 1 b) u (Pi.single a 1) =
         fderiv ℝ (fderiv ℝ fun w => F w 1) u (Pi.single a 1) (Pi.single b 1) := fun a b =>
       congrArg (· (Pi.single a 1)) (((ContinuousLinearMap.apply ℝ ℝ (Pi.single b 1)).hasFDerivAt
         ).comp u (((Fi 1).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable
           (by simp) u).hasFDerivAt).fderiv
     have sy := (((Fi 1).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffAt
       (x := u)).isSymmSndFDerivAt (by simp)
     change P 0 0 u * P 1 1 u - P 0 1 u * P 1 0 u = Q 0 u - Q 1 u
     rw [ml 0, ml 1, show (1 : Fin 2) - 0 = 1 from rfl, show (1 : Fin 2) - 1 = 0 from rfl,
       hp 0 1, hp 1 0, sy.eq (Pi.single 0 1) (Pi.single 1 1)]; ring
   have qc : ∀ j, Continuous (Q j) := fun j => (s5_pdc j ((Fi 0).mul (Ps 1 (1 - j)))).continuous
   have qj : ∀ j x, (∫ r in (0 : ℝ)..1, Q j (ins j x r)) =
       MR 0 j * P 1 (1 - j) (ins j x 0) := fun j x => by
     rw [ft j ((Fi 0).mul (Ps 1 (1 - j))) x, ej, Pp, congrFun (Fe _ (Pi.single j 1)) 0]
     simp only [s5_zr, s5_cmv, mulVec_single_one, Pi.add_apply, col_apply, add_mul,
       add_sub_cancel_left]; rfl
   simp_rw [dv]; rw [integral_sub (s5_di (qc 0)) (s5_di (qc 1)), fb0 (qc 0), fb1 (qc 1)]
   simp_rw [show ∀ t, (∫ s in (0 : ℝ)..1, Q 0 ![s, t]) = MR 0 0 * P 1 1 ![0, t] from qj 0,
     show ∀ s, (∫ t in (0 : ℝ)..1, Q 1 ![s, t]) = MR 0 1 * P 1 0 ![s, 0] from qj 1,
     intervalIntegral.integral_const_mul, show (∫ t in (0 : ℝ)..1, P 1 1 ![0, t]) = MR 1 1 from
       pj 1 1 0, show (∫ s in (0 : ℝ)..1, P 1 0 ![s, 0]) = MR 1 0 from pj 1 0 0]
   simp [torusDegree, MR, det_fin_two]
private lemma s5_deq {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (A : s5_MR) :
   distToCO (s5_g L₁) (s5_g L₂) A = distToCO 1 1 (diagonal ![1, L₂] * A * diagonal ![1, L₁⁻¹]) ∧
   distToCO (s5_g L₁) (s5_g L₂) A = sqrt (s5_qf L₁ L₂ A) / (sqrt 2 * L₁) := by
 have hd : ∀ {L : ℝ}, 0 < L → 0 < (diagonal ![1, L⁻¹] : s5_MR).det ∧
     (diagonal ![1, L⁻¹] : s5_MR).transpose * s5_g L * diagonal ![1, L⁻¹] = 1 :=
   fun h => ⟨by simp [det_diagonal, Fin.prod_univ_two, h],
     by ext i j; fin_cases i <;> fin_cases j <;> simp [s5_g, h.ne', sq]⟩
 have h1 : distToCO (s5_g L₁) (s5_g L₂) A =
     distToCO 1 1 (diagonal ![1, L₂] * A * diagonal ![1, L₁⁻¹]) := by
   have hi := distToCO_chart_invariant (G := s5_g L₁) (H := s5_g L₂) (hd hL₁).1 (hd hL₂).1 A
   rw [(hd hL₁).2, (hd hL₂).2, show (diagonal ![1, L₂⁻¹] : s5_MR)⁻¹ = diagonal ![1, L₂] from
     inv_eq_left_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [hL₂.ne'])] at hi
   exact hi.symm
 refine ⟨h1, h1.trans ?_⟩; rw [(distToCO_fin_two_sq_and_convex _).1]
 set B := diagonal ![1, L₂] * A * diagonal ![1, L₁⁻¹]
 rw [show ((B 0 0 - B 1 1) ^ 2 + (B 0 1 + B 1 0) ^ 2) / 2 = s5_qf L₁ L₂ A / (2 * L₁ ^ 2) by
   simp only [B, s5_qf, mul_apply, diagonal_apply, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq,
     ↓reduceIte, cons_val_zero, cons_val_one, cons_val_fin_one, mul_zero, zero_mul, add_zero,
     zero_add, one_mul, mul_one]; have := hL₁.ne'; field_simp,
   sqrt_div (by positivity), sqrt_mul zero_le_two, sqrt_sq hL₁.le]
private lemma s5_pdt {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) {f : FlatTorus → FlatTorus}
   (hf : IsSmoothImmersion (s5_R L₁ hL₁) (s5_R L₂ hL₂) f) (x : FlatTorus) {A : s5_MR}
   (hA : ∀ e₁ ∈ range torusChart, x ∈ e₁.source →
     ∀ e₂ ∈ range torusChart, f x ∈ e₂.source → localJacobian e₁ e₂ f x = A) :
   pointwiseDistortion (s5_R L₁ hL₁) (s5_R L₂ hL₂) f x = distToCO (s5_g L₁) (s5_g L₂) A := by
 obtain ⟨e₁, h₁, x₁⟩ := s5_cov x; obtain ⟨e₂, h₂, x₂⟩ := s5_cov (f x)
 rw [pointwiseDistortion_eq_chart _ _ hf.1.continuousAt h₁ x₁ h₂ x₂
   ((hf.2 x e₁ h₁ x₁ e₂ h₂ x₂).1.differentiableWithinAt (by simp)), hA e₁ h₁ x₁ e₂ h₂ x₂]; rfl
private lemma s5_men {L₁ L₂ p : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (M : s5_MZ) (hd : M.det ≠ 0) :
   conformalEnergy (s5_R L₁ hL₁) (s5_R L₂ hL₂) p (torusMapOfMatrix M) =
     L₁ * (sqrt (s5_qf L₁ L₂ (s5_mr M)) / (sqrt 2 * L₁)) ^ p := by
 obtain ⟨hi, hj⟩ := s5_mimm hL₁ hL₂ M hd
 simp_rw [conformalEnergy, fun x => (s5_pdt hL₁ hL₂ hi x (hj x)).trans (s5_deq hL₁ hL₂ _).2]
 rw [integral_const, smul_eq_mul, s5_vr hL₁]
private lemma s5_men_diag {L₁ L₂ p : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) {r q : ℤ}
   (hr : 0 < r) (hq : 0 < q) :
   conformalEnergy (s5_R L₁ hL₁) (s5_R L₂ hL₂) p (torusMapOfMatrix (diagonal ![r, q])) =
     L₁ * (|L₁ * r - L₂ * q| / (sqrt 2 * L₁)) ^ p := by
 rw [s5_men hL₁ hL₂ _ (by simp [det_diagonal, Fin.prod_univ_two, hr.ne', hq.ne'])]
 simp [s5_qf, sqrt_sq_eq_abs]
private lemma s5_mcf {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) {M : s5_MZ} (hd : M.det ≠ 0)
   (hq : s5_qf L₁ L₂ (s5_mr M) = 0) :
   IsOrientationPreservingImmersion (s5_R L₁ hL₁) (s5_R L₂ hL₂) (torusMapOfMatrix M) ∧
   IsSmoothConformalImmersion (s5_R L₁ hL₁) (s5_R L₂ hL₂) (torusMapOfMatrix M) := by
 have e1 : s5_mr M 0 0 * L₁ = L₂ * s5_mr M 1 1 := by
   nlinarith [sq_nonneg (s5_mr M 0 1 + L₁ * L₂ * s5_mr M 1 0)]
 have e2 : s5_mr M 0 1 = -(L₁ * L₂ * s5_mr M 1 0) := by
   nlinarith [sq_nonneg (L₁ * s5_mr M 0 0 - L₂ * s5_mr M 1 1)]
 have md : (M.det : ℝ) = (s5_mr M).det := by simp [det_fin_two]
 have dn : 0 ≤ L₁ * M.det := by
   rw [md, det_fin_two, show L₁ * (s5_mr M 0 0 * s5_mr M 1 1 - s5_mr M 0 1 * s5_mr M 1 0) =
     L₂ * s5_mr M 1 1 ^ 2 + L₁ ^ 2 * L₂ * s5_mr M 1 0 ^ 2 by
     linear_combination s5_mr M 1 1 * e1 - L₁ * s5_mr M 1 0 * e2]; positivity
 have dp : 0 < M.det :=
   lt_of_le_of_ne (by exact_mod_cast nonneg_of_mul_nonneg_right dn hL₁) hd.symm
 have nz : s5_mr M ≠ 0 := fun h => hd (by exact_mod_cast (by simp [md, h] : (M.det : ℝ) = 0))
 have co : s5_mr M ∈ ConformalMatrices (s5_g L₁) (s5_g L₂) :=
   (((distToCO_basic_properties (by norm_num) (s5_pd hL₁) (s5_pd hL₂) (s5_mr M) 0).2.2.2.2.2.mp
     (by simp [(s5_deq hL₁ hL₂ _).2, hq])).resolve_left nz)
 obtain ⟨hi, hj⟩ := s5_mimm hL₁ hL₂ M hd
 exact ⟨s5_moimm hL₁ hL₂ M dp, hi, fun x e₁ h₁ x₁ e₂ h₂ x₂ => hj x e₁ h₁ x₁ e₂ h₂ x₂ ▸ co.2⟩
private lemma s5_sgn {d : s5_V → ℝ} (hc : Continuous d) (hn : ∀ u, d u ≠ 0) :
   ∃ ε : ℤ, (ε : ℝ) ^ 2 = 1 ∧ ∀ u, 0 < (ε : ℝ) * d u := by
 set ε : ℤ := if 0 < d 0 then 1 else -1
 have hε : (ε : ℝ) ^ 2 = 1 := by dsimp [ε]; split_ifs <;> norm_num
 have h0 : 0 < (ε : ℝ) * d 0 := by
   dsimp [ε]; split_ifs with h
   · simpa using h
   · simpa using lt_of_le_of_ne (not_lt.mp h) (hn 0)
 refine ⟨ε, hε, fun u => lt_of_not_ge fun h => ?_⟩
 obtain ⟨z, -, hz⟩ := isPreconnected_univ.intermediate_value₂ (mem_univ u) (mem_univ 0)
   (continuous_const.mul hc).continuousOn continuousOn_const h h0.le
 exact hn z ((mul_eq_zero.mp (hz : (ε : ℝ) * d z = 0)).resolve_left fun e => by simp [e] at hε)
private lemma s5_jen {L₁ L₂ p : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hp : 1 ≤ p)
   {f : FlatTorus → FlatTorus} (hf : IsSmoothImmersion (s5_R L₁ hL₁) (s5_R L₂ hL₂) f) :
   torusDegree f ≠ 0 ∧ L₁ * (sqrt (s5_qf L₁ L₂ (s5_mr (torusLinearMap f))) / (sqrt 2 * L₁)) ^ p ≤
     conformalEnergy (s5_R L₁ hL₁) (s5_R L₂ hL₂) p f := by
 let g₁ := s5_R L₁ hL₁; let g₂ := s5_R L₂ hL₂
 obtain ⟨F, Fs, -, -, hj, dne, hm, hd⟩ := torus_smooth_lift_jacobian hL₁ hL₂ hf
 have DFc := s5_dfc Fs; obtain ⟨ε, -, sg⟩ := s5_sgn (d := fun u => (s5_jm F u).det)
   DFc.matrix_det dne
 have dnz : torusDegree f ≠ 0 := by
   have dc : Continuous fun u => (ε : ℝ) * (s5_jm F u).det := continuous_const.mul DFc.matrix_det
   obtain ⟨u₀, -, m0⟩ := (isCompact_univ_pi fun _ : Fin 2 => isCompact_Icc (a := (0 : ℝ))
     (b := 1)).exists_isMinOn ⟨0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩ dc.continuousOn
   have hi := setIntegral_mono_on (integrableOn_const (by simp [s5_dv])) (s5_di dc) s5_dm
     fun _ hu => m0 (s5_ds hu)
   simp only [integral_const, Measure.real, Measure.restrict_apply_univ, s5_dv, ENNReal.toReal_one,
     one_smul, integral_const_mul, hd] at hi
   exact fun h => by rw [h, Int.cast_zero, mul_zero] at hi; linarith [sg u₀]
 refine ⟨dnz, ?_⟩
 let φ : s5_MR → ℝ := fun A => distToCO (s5_g L₁) (s5_g L₂) A ^ p
 let sc : s5_MR →ₗ[ℝ] s5_MR :=
   { toFun := fun A => diagonal ![1, L₂] * A * diagonal ![1, L₁⁻¹]
     map_add' := fun _ _ => by rw [Matrix.mul_add, Matrix.add_mul]
     map_smul' := fun _ _ => by simp }
 have φv : ConvexOn ℝ univ φ := by
   have h1 : ∀ A, φ A = distToCO 1 1 (sc A) ^ p := fun A => congrArg (· ^ p) (s5_deq hL₁ hL₂ A).1
   simpa [Function.comp_def, ← h1] using
     ((distToCO_fin_two_sq_and_convex 0).2.2.2 p hp).comp_linearMap sc
 have φe : ∀ A, φ A = (sqrt (s5_qf L₁ L₂ A) / (sqrt 2 * L₁)) ^ p :=
   fun A => congrArg (· ^ p) (s5_deq hL₁ hL₂ A).2
 have φc : Continuous φ := by
   rw [funext φe]
   exact Continuous.rpow_const (by dsimp [s5_qf]; fun_prop) fun _ => Or.inr (by linarith)
 let μ := volume.restrict s5_dom; have : IsProbabilityMeasure μ := ⟨by simp [μ, s5_dv]⟩
 let DFf : s5_V → Fin 2 → Fin 2 → ℝ := s5_jm F
 have DFi : Integrable DFf μ := s5_di (show Continuous DFf from DFc)
 let φf : (Fin 2 → Fin 2 → ℝ) → ℝ := φ
 have jn : φf (∫ u, DFf u ∂μ) ≤ ∫ u, φf (DFf u) ∂μ :=
   (show ConvexOn ℝ univ φf from φv).map_integral_le (show Continuous φf from φc).continuousOn
     isClosed_univ (Eventually.of_forall fun _ => mem_univ _) DFi (s5_di (φc.comp DFc))
 rw [show (∫ u, DFf u ∂μ) = s5_mr (torusLinearMap f) from funext fun i => funext fun j => by
   rw [← hm i j]
   exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).comp
     (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℝ) i)).integral_comp_comm
     DFi).symm] at jn
 have pt : ∀ u, pointwiseDistortion g₁ g₂ f (torusProj u) ^ p = φ (s5_jm F u) :=
   fun u => congrArg (· ^ p) (s5_pdt hL₁ hL₂ hf _ (hj u))
 rw [conformalEnergy, show g₁.vol = s5_vol L₁ from rfl, s5_vol, integral_smul_measure,
   ENNReal.toReal_ofReal hL₁.le, smul_eq_mul, integral_map s5_pc.aemeasurable
   (s5_pcont (φc.comp DFc) pt).aestronglyMeasurable]
 rw [setIntegral_congr_fun s5_dm fun u _ => pt u, ← φe]; exact mul_le_mul_of_nonneg_left jn hL₁.le
private lemma s5_odp {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) {f : FlatTorus → FlatTorus}
   (hf : IsOrientationPreservingImmersion (s5_R L₁ hL₁) (s5_R L₂ hL₂) f) : 0 < torusDegree f := by
 obtain ⟨F, -, -, -, hj, -, -, hd⟩ := torus_smooth_lift_jacobian hL₁ hL₂ hf.1
 have nn : (0 : ℝ) ≤ torusDegree f := hd ▸ setIntegral_nonneg s5_dm fun u _ => by
   obtain ⟨e₁, h₁, x₁⟩ := s5_cov (torusProj u); obtain ⟨e₂, h₂, x₂⟩ := s5_cov (f _)
   rw [← hj u e₁ h₁ x₁ e₂ h₂ x₂]; exact (hf.2 _ e₁ h₁ x₁ e₂ h₂ x₂).le
 exact lt_of_le_of_ne (by exact_mod_cast nn) (s5_jen hL₁ hL₂ le_rfl hf.1).1.symm
private lemma s5_iil {X : Type*} {P : X → Prop} {E : X → ℝ} {m : ℝ}
   (h : IsLeast (E '' { x | P x }) m) : (⨅ x : { x // P x }, E x.1) = m := by
 rw [iInf, show (range fun x : { x // P x } => E x.1) = E '' { x | P x } by ext; simp]
 exact h.csInf_eq
private theorem s5_conf_iff_p {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
   IsClosedManifold (flatTorusRiemannian L₁ hL₁) ∧
   (flatTorusRiemannian L₁ hL₁).vol.real Set.univ = L₁ ∧
   ((∃ f : FlatTorus → FlatTorus,
       IsSmoothConformalImmersion (flatTorusRiemannian L₁ hL₁) (flatTorusRiemannian L₂ hL₂) f) ↔
     (∃ q : ℚ, L₂ / L₁ = (q : ℝ)) ∨ (∃ q : ℚ, L₁ * L₂ = (q : ℝ))) := by
 refine ⟨isClosedManifold_flatTorus hL₁, s5_vr hL₁, ⟨?_, ?_⟩⟩
 · rintro ⟨f, hi, hcf⟩
   obtain ⟨F, Fs, -, -, hj, dne, hm, -⟩ := torus_smooth_lift_jacobian hL₁ hL₂ hi
   obtain ⟨ε, hε, sg⟩ := s5_sgn (d := fun u => (s5_jm F u).det) (s5_dfc Fs).matrix_det dne
   have cr : ∀ u, L₁ * s5_jm F u 0 0 = ε * L₂ * s5_jm F u 1 1 ∧
       (ε : ℝ) * s5_jm F u 0 1 = -(L₁ * L₂ * s5_jm F u 1 0) := fun u => by
     let B := s5_jm F u * diagonal ![1, (ε : ℝ)]
     obtain ⟨e₁, h₁, x₁⟩ := s5_cov (torusProj u); obtain ⟨e₂, h₂, x₂⟩ := s5_cov (f _)
     obtain ⟨c, hc, ce⟩ := hcf _ e₁ h₁ x₁ e₂ h₂ x₂; rw [hj u e₁ h₁ x₁ e₂ h₂ x₂] at ce
     change (s5_jm F u).transpose * s5_g L₂ * s5_jm F u = (c ^ 2) • s5_g L₁ at ce
     have co : B ∈ ConformalMatrices (s5_g L₁) (s5_g L₂) :=
       ⟨by simpa [B, det_mul, det_diagonal, Fin.prod_univ_two, mul_comm] using sg u, c, hc, by
         rw [show B.transpose * s5_g L₂ * B =
           diagonal ![1, (ε : ℝ)] * ((s5_jm F u).transpose * s5_g L₂ * s5_jm F u) *
             diagonal ![1, (ε : ℝ)] by simp [B, Matrix.mul_assoc], ce]
         ext i j; fin_cases i <;> fin_cases j <;> simp [s5_g]
         linear_combination c ^ 2 * L₁ ^ 2 * hε⟩
     have d0 : distToCO (s5_g L₁) (s5_g L₂) B = 0 :=
       (distToCO_basic_properties (by norm_num) (s5_pd hL₁) (s5_pd hL₂) B 0).2.2.2.2.2.mpr
         (Or.inr co)
     rw [(s5_deq hL₁ hL₂ B).2, div_eq_zero_iff, or_iff_left (by positivity),
       sqrt_eq_zero (by dsimp [s5_qf]; positivity)] at d0
     simp only [s5_qf, B, mul_diagonal, Fin.isValue, cons_val_zero, cons_val_one,
       cons_val_fin_one, mul_one] at d0
     exact ⟨by nlinarith [sq_nonneg (s5_jm F u 0 1 * ε + L₁ * L₂ * s5_jm F u 1 0)],
       by nlinarith [sq_nonneg (L₁ * s5_jm F u 0 0 - L₂ * (s5_jm F u 1 1 * ε))]⟩
   set M := torusLinearMap f
   have h1 : L₁ * M 0 0 = ε * L₂ * M 1 1 := by
     have := setIntegral_congr_fun (μ := volume) s5_dm fun u _ => (cr u).1
     rw [integral_const_mul, integral_const_mul, hm, hm] at this; simpa [M] using this
   have h2 : (ε : ℝ) * M 0 1 = -(L₁ * L₂) * M 1 0 := by
     have := setIntegral_congr_fun (μ := volume) s5_dm fun u _ => (cr u).2
     simp_rw [← neg_mul] at this
     rw [integral_const_mul, integral_const_mul, hm, hm] at this; simpa [M] using this
   by_cases h11 : M 1 1 ≠ 0
   · refine Or.inl ⟨(ε * M 0 0 : ℚ) / M 1 1, ?_⟩
     have : (M 1 1 : ℝ) ≠ 0 := by exact_mod_cast h11
     have := hL₁.ne'; push_cast; field_simp; linear_combination -(ε : ℝ) * h1 - L₂ * M 1 1 * hε
   · have h10 : (M 1 0 : ℝ) ≠ 0 := by
       have hd := (s5_jen hL₁ hL₂ le_rfl hi).1
       exact_mod_cast fun h : M 1 0 = 0 => hd (by
         simp [torusDegree, show torusLinearMap f = M from rfl, det_fin_two, not_not.mp h11, h])
     exact Or.inr ⟨(-ε * M 0 1 : ℚ) / M 1 0, by push_cast; field_simp; linarith⟩
 · rintro (⟨q, hq⟩ | ⟨q, hq⟩)
   · have hn : 0 < q.num :=
       Rat.num_pos.mpr (by exact_mod_cast (hq ▸ div_pos hL₂ hL₁ : (0 : ℝ) < q))
     have : (q.den : ℝ) ≠ 0 := by positivity
     have := hL₁.ne'
     refine ⟨_, (s5_mcf hL₁ hL₂ (M := diagonal ![q.num, q.den])
       (by simp [det_diagonal, Fin.prod_univ_two, hn.ne', q.pos.ne']) ?_).2⟩
     rw [Rat.cast_def] at hq; field_simp at hq; simp [s5_qf, hq]
   · have hn : 0 < q.num :=
       Rat.num_pos.mpr (by exact_mod_cast (hq ▸ mul_pos hL₁ hL₂ : (0 : ℝ) < q))
     have : (q.den : ℝ) ≠ 0 := by positivity
     let M : s5_MZ := ![![0, -q.num], ![q.den, 0]]
     have md : 0 < M.det := by rw [det_fin_two]; simpa [M] using mul_pos hn (by simp [q.pos])
     refine ⟨_, (s5_mcf hL₁ hL₂ (M := M) md.ne' ?_).2⟩
     rw [Rat.cast_def] at hq; field_simp at hq
     rw [show s5_mr M = ![![0, -(q.num : ℝ)], ![(q.den : ℝ), 0]] by
       ext a b; change Int.cast (M a b) = _; fin_cases a <;> fin_cases b <;> simp [M]]
     simp [s5_qf]; nlinarith
private lemma s5_dir {α η : ℝ} (hα : 0 < α) (hη : 0 < η) :
   ∃ r q : ℤ, 0 < r ∧ 0 < q ∧ |(r : ℝ) - q * α| < η := by
 obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / α) (1 / η))
 have Nr : 0 < (N : ℝ) := ((one_div_pos.mpr hα).trans_le (le_max_left _ _)).trans hN
 let fl : ℕ → ℤ := fun k => Int.floor ((N : ℝ) * Int.fract (k * α))
 have hfl : ∀ k, 0 ≤ fl k ∧ fl k < N := fun k =>
   ⟨Int.floor_nonneg.mpr (mul_nonneg Nr.le (Int.fract_nonneg _)),
     Int.floor_lt.mpr (by exact_mod_cast mul_lt_of_lt_one_right Nr (Int.fract_lt_one _))⟩
 obtain ⟨k₁, k₂, ne, hb⟩ := Fintype.exists_ne_map_eq_of_card_lt
   (fun k : Fin (N + 1) => (⟨(fl k.1).toNat, by have := hfl k.1; omega⟩ : Fin N)) (by simp)
 have fe : fl k₁.1 = fl k₂.1 := by
   have := congrArg Fin.val hb; dsimp at this; have := hfl k₁.1; have := hfl k₂.1; omega
 obtain ⟨a, b, ab, hs⟩ : ∃ a b, a < b ∧ fl a = fl b := (lt_or_gt_of_ne
   (Fin.val_ne_of_ne ne)).elim (fun h => ⟨_, _, h, fe⟩) fun h => ⟨_, _, h, fe.symm⟩
 set q : ℤ := b - a; set r : ℤ := Int.floor ((b : ℝ) * α) - Int.floor ((a : ℝ) * α)
 have dl : |(r : ℝ) - q * α| < 1 / N := by
   rw [abs_sub_comm, show (q : ℝ) * α - r = Int.fract (b * α) - Int.fract (a * α) by
     simp only [q, r, Int.fract]; push_cast; ring, abs_lt]
   set m := fl a
   have : (m : ℝ) ≤ N * Int.fract (b * α) := hs ▸ Int.floor_le _
   have : (N : ℝ) * Int.fract (b * α) < m + 1 := hs ▸ Int.lt_floor_add_one _
   have : (m : ℝ) ≤ N * Int.fract (a * α) := Int.floor_le _
   have : (N : ℝ) * Int.fract (a * α) < m + 1 := Int.lt_floor_add_one _
   exact ⟨by rw [neg_lt, neg_sub, lt_div_iff₀ Nr]; linarith, (lt_div_iff₀ Nr).mpr (by linarith)⟩
 have q1 : 1 ≤ q := by omega
 have h1 := (one_div_lt Nr hα).mpr ((le_max_left _ _).trans_lt hN)
 have h2 := le_mul_of_one_le_left hα.le (by exact_mod_cast q1 : (1 : ℝ) ≤ q)
 exact ⟨r, q, by exact_mod_cast (by linarith [(abs_lt.mp dl).1] : (0 : ℝ) < r), by omega,
   dl.trans ((one_div_lt Nr hη).mpr ((le_max_right _ _).trans_lt hN))⟩
private lemma s5_enn {g₁ g₂ : OrientedRiemannianStructure 2 FlatTorus} {p : ℝ}
   (f : FlatTorus → FlatTorus) : 0 ≤ conformalEnergy g₁ g₂ p f :=
 integral_nonneg fun x => let c₁ := Classical.choose_spec (g₁.cover x)
   let c₂ := Classical.choose_spec (g₂.cover (f x))
   rpow_nonneg (distToCO_basic_properties (by norm_num)
     (g₁.metric_posDef _ c₁.1 _ ((Classical.choose (g₁.cover x)).map_source c₁.2))
     (g₂.metric_posDef _ c₂.1 _ ((Classical.choose (g₂.cover (f x))).map_source c₂.2)) _ 0).1 p
private lemma s5_if0 {ι : Type*} {E : ι → ℝ} (hn : ∀ i, 0 ≤ E i) (hs : ∀ ε > 0, ∃ i, E i < ε) :
   (⨅ i, E i) = 0 :=
 le_antisymm (le_of_forall_pos_le_add fun ε hε => by
   obtain ⟨i, hi⟩ := hs ε hε; rw [zero_add]
   exact (ciInf_le (f := E) ⟨0, by rintro _ ⟨j, rfl⟩; exact hn j⟩ i).trans hi.le)
   (Real.iInf_nonneg hn)
private lemma s5_sm {L₁ L₂ p : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hp : 0 < p) {ε : ℝ}
   (hε : 0 < ε) : ∃ f, IsOrientationPreservingImmersion (s5_R L₁ hL₁) (s5_R L₂ hL₂) f ∧
     conformalEnergy (s5_R L₁ hL₁) (s5_R L₂ hL₂) p f < ε := by
 have ep : 0 < ε / (2 * L₁) := div_pos hε (mul_pos two_pos hL₁)
 set η := (ε / (2 * L₁)) ^ (1 / p)
 obtain ⟨r, q, r0, q0, dl⟩ := s5_dir (div_pos hL₂ hL₁) (rpow_pos_of_pos ep _)
 refine ⟨_, s5_moimm hL₁ hL₂ (diagonal ![r, q])
   (by simpa [det_diagonal, Fin.prod_univ_two] using mul_pos r0 q0), ?_⟩
 rw [s5_men_diag hL₁ hL₂ r0 q0, show |L₁ * r - L₂ * q| / (sqrt 2 * L₁) =
   |(r : ℝ) - q * (L₂ / L₁)| / sqrt 2 by
   rw [show L₁ * (r : ℝ) - L₂ * q = L₁ * (r - q * (L₂ / L₁)) by
       rw [mul_sub, mul_left_comm, mul_div_cancel₀ _ hL₁.ne']; ring,
     abs_mul, abs_of_pos hL₁, mul_comm (sqrt 2), mul_div_mul_left _ _ hL₁.ne']]
 have hle : |(r : ℝ) - q * (L₂ / L₁)| / sqrt 2 ≤ η :=
   (div_le_self (abs_nonneg _) (by rw [← sqrt_one]; exact sqrt_le_sqrt one_le_two)).trans dl.le
 refine (mul_le_mul_of_nonneg_left
   (rpow_le_rpow (div_nonneg (abs_nonneg _) (sqrt_nonneg 2)) hle hp.le) hL₁.le).trans_lt ?_
 rw [← rpow_mul ep.le, one_div_mul_cancel hp.ne', rpow_one,
   ← div_div, mul_comm, div_mul_cancel₀ _ hL₁.ne']; exact half_lt_self hε
private theorem s5_univ_inf_p {L₁ L₂ p : ℝ}
   (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hp : 0 < p) :
   (⨅ f : { f : FlatTorus → FlatTorus //
       IsOrientationPreservingImmersion (flatTorusRiemannian L₁ hL₁)
         (flatTorusRiemannian L₂ hL₂) f },
     conformalEnergy (flatTorusRiemannian L₁ hL₁) (flatTorusRiemannian L₂ hL₂) p f.1) = 0 ∧
   (⨅ f : { f : FlatTorus → FlatTorus //
       IsSmoothImmersion (flatTorusRiemannian L₁ hL₁) (flatTorusRiemannian L₂ hL₂) f },
     conformalEnergy (flatTorusRiemannian L₁ hL₁) (flatTorusRiemannian L₂ hL₂) p f.1) = 0 :=
 ⟨s5_if0 (fun f => s5_enn f.1) fun _ hε => let ⟨f, h, l⟩ := s5_sm hL₁ hL₂ hp hε; ⟨⟨f, h⟩, l⟩,
  s5_if0 (fun f => s5_enn f.1) fun _ hε => let ⟨f, h, l⟩ := s5_sm hL₁ hL₂ hp hε; ⟨⟨f, h.1⟩, l⟩⟩
private theorem s5_pell_p {p : ℝ} (hp : 0 < p) :
   let g₁ := flatTorusRiemannian 1 zero_lt_one
   let g₂ := flatTorusRiemannian (Real.sqrt 2) (Real.sqrt_pos.mpr zero_lt_two)
   (∀ k : ℕ, ((pellPair k).1 : ℤ) ^ 2 - 2 * ((pellPair k).2 : ℤ) ^ 2 = (-1 : ℤ) ^ k) ∧
   (∀ k : ℕ, 1 ≤ k →
     IsOrientationPreservingImmersion g₁ g₂ (pellCovering k) ∧
     torusDegree (pellCovering k) = ((pellPair k).1 : ℤ) * ((pellPair k).2 : ℤ) ∧
     conformalEnergy g₁ g₂ p (pellCovering k) =
       ((Real.sqrt 2 - 1) ^ k / Real.sqrt 2) ^ p) ∧
   Filter.Tendsto (fun k : ℕ => conformalEnergy g₁ g₂ p (pellCovering k))
     Filter.atTop (nhds 0) ∧
   (⨅ f : { f : FlatTorus → FlatTorus // IsSmoothImmersion g₁ g₂ f },
     conformalEnergy g₁ g₂ p f.1) = 0 ∧
   ¬ ∃ f : FlatTorus → FlatTorus, IsSmoothConformalImmersion g₁ g₂ f := by
 intro g₁ g₂; have s2p : 0 < sqrt 2 := sqrt_pos.mpr zero_lt_two
 have s2 : sqrt 2 ^ 2 = 2 := sq_sqrt zero_le_two
 have h1s : 1 < sqrt 2 := by nlinarith
 have h2s : sqrt 2 < 2 := by nlinarith
 have pl : ∀ k, ((pellPair k).1 : ℤ) ^ 2 - 2 * ((pellPair k).2 : ℤ) ^ 2 = (-1 : ℤ) ^ k := by
   intro k; induction k with | zero => simp [pellPair] | succ k ih =>
     simp only [pellPair, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_succ]; linarith
 have df : ∀ k, ((pellPair k).1 : ℝ) - sqrt 2 * (pellPair k).2 = (1 - sqrt 2) ^ k := fun k => by
   induction k with | zero => simp [pellPair] | succ k ih =>
     simp only [pellPair, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_succ, ← ih]; nlinarith
 have ps : ∀ m, 1 ≤ (pellPair (m + 1)).1 ∧ 1 ≤ (pellPair (m + 1)).2 := fun m => by
   induction m with | zero => simp [pellPair] | succ m ih => rw [pellPair]; dsimp only []; omega
 have kp : ∀ k, 1 ≤ k → IsOrientationPreservingImmersion g₁ g₂ (pellCovering k) ∧
     torusDegree (pellCovering k) = (pellPair k).1 * (pellPair k).2 ∧
     conformalEnergy g₁ g₂ p (pellCovering k) = ((sqrt 2 - 1) ^ k / sqrt 2) ^ p := fun k hk => by
   obtain ⟨a, b⟩ : 1 ≤ (pellPair k).1 ∧ 1 ≤ (pellPair k).2 := by
     simpa [Nat.sub_add_cancel hk] using ps (k - 1)
   let M : s5_MZ := diagonal ![(pellPair k).1, (pellPair k).2]
   refine ⟨s5_moimm zero_lt_one s2p M (by
       simp only [M, det_diagonal, Fin.prod_univ_two, cons_val_zero, cons_val_one]; positivity),
     by simp [pellCovering, torusDegree, s5_lmm, det_diagonal, Fin.prod_univ_two], ?_⟩
   rw [pellCovering, s5_men_diag zero_lt_one s2p (by omega) (by omega)]
   simp [df k, abs_pow, abs_of_neg (by linarith : 1 - sqrt 2 < 0)]
 have tr : Tendsto (fun k => conformalEnergy g₁ g₂ p (pellCovering k)) atTop (nhds 0) :=
   (show Tendsto (fun k : ℕ => ((sqrt 2 - 1) ^ k / sqrt 2) ^ p) atTop (nhds 0) by
     simpa [zero_rpow hp.ne'] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith)
       (by linarith)).div_const (sqrt 2)).rpow_const (Or.inr hp.le)).congr'
     (by filter_upwards [eventually_ge_atTop 1] with k hk; exact (kp k hk).2.2.symm)
 refine ⟨pl, kp, tr, (s5_univ_inf_p zero_lt_one s2p hp).2, ?_⟩
 rw [(s5_conf_iff_p zero_lt_one s2p).2.2]
 have ir : ∀ q : ℚ, (q : ℝ) ^ 2 ≠ 2 := fun q hq => by
   have hn : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
     have : (q.den : ℝ) ≠ 0 := by positivity
     rw [Rat.cast_def] at hq; field_simp at hq; exact_mod_cast (Int.natAbs_sq _).trans
       (by exact_mod_cast (by linarith : (q.num : ℝ) ^ 2 = 2 * q.den ^ 2) :
         q.num ^ 2 = 2 * (q.den : ℤ) ^ 2)
   obtain ⟨k, hk⟩ := Nat.prime_two.dvd_of_dvd_pow ⟨_, hn⟩
   have hd : q.den ^ 2 = 2 * k ^ 2 := by nlinarith
   exact absurd (Nat.dvd_gcd ⟨k, hk⟩ (Nat.prime_two.dvd_of_dvd_pow ⟨k ^ 2, hd⟩))
     (by rw [q.reduced]; norm_num)
 rintro (⟨q, hq⟩ | ⟨q, hq⟩) <;> exact ir q (by simp [← hq, s2])
private theorem s5_diffeo_min_p {L₁ L₂ p : ℝ}
   (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hp : 1 ≤ p) :
   let g₁ := flatTorusRiemannian L₁ hL₁
   let g₂ := flatTorusRiemannian L₂ hL₂
   let m₀ := L₁ * (min |L₂ - L₁| |1 - L₁ * L₂| / (Real.sqrt 2 * L₁)) ^ p
   IsLeast (conformalEnergy g₁ g₂ p '' { f | IsSmoothOrientedDiffeo g₁ g₂ f }) m₀ ∧
   ((⨅ f : { f : FlatTorus → FlatTorus // IsSmoothOrientedDiffeo g₁ g₂ f },
       conformalEnergy g₁ g₂ p f.1) = 0 ↔
     L₂ = L₁ ∨ L₁ * L₂ = 1) := by
 intro g₁ g₂ m₀; have p0 : 0 < p := zero_lt_one.trans_le hp
 let Mr : s5_MZ := ![![0, -1], ![1, 0]]; have dr : Mr.det = 1 := by rw [det_fin_two]; simp [Mr]
 have mem : m₀ ∈ conformalEnergy g₁ g₂ p '' { f | IsSmoothOrientedDiffeo g₁ g₂ f } :=
   (le_total |L₂ - L₁| |1 - L₁ * L₂|).elim
     (fun h => ⟨_, s5_mdiff hL₁ hL₂ 1 det_one, by
       rw [s5_men hL₁ hL₂ 1 (by simp)]; dsimp [m₀]; rw [min_eq_left h]
       simp [s5_qf, sqrt_sq_eq_abs, abs_sub_comm]⟩)
     (fun h => ⟨_, s5_mdiff hL₁ hL₂ Mr dr, by
       rw [s5_men hL₁ hL₂ Mr (by omega), show s5_mr Mr = ![![(0 : ℝ), -1], ![1, 0]] by
         ext a b; change Int.cast (Mr a b) = _; fin_cases a <;> fin_cases b <;> simp [Mr]]
       dsimp [m₀]; rw [min_eq_right h]
       simp [s5_qf, sqrt_sq_eq_abs, show (-1 + L₁ * L₂) ^ 2 = (1 - L₁ * L₂) ^ 2 by ring]⟩)
 have z2 : ∀ {z : ℤ}, z ≠ 0 → 0 ≤ (z : ℝ) ^ 2 - 1 := fun {z} h => sub_nonneg.mpr
   (by exact_mod_cast (by nlinarith [Int.one_le_abs h, sq_abs z] : 1 ≤ z ^ 2))
 have lst : IsLeast (conformalEnergy g₁ g₂ p '' { f | IsSmoothOrientedDiffeo g₁ g₂ f }) m₀ := by
   refine ⟨mem, ?_⟩; rintro _ ⟨f, ⟨fi, hl, -, ho, hi, -⟩, rfl⟩; set M := torusLinearMap f
   have du : (torusLinearMap fi).det * M.det = 1 := by
     rw [← det_mul, ← s5_lmc ho.1.1 hi.1, show fi ∘ f = id from funext hl,
       s5_lme (M := 1) continuous_id continuous_id (fun _ => rfl) fun _ _ => by
         ext i; fin_cases i <;> simp [s5_zr, s5_mr], det_one]
   have d1 : M.det = 1 := le_antisymm
     (Int.le_of_dvd zero_lt_one ⟨_, mul_comm _ M.det ▸ du.symm⟩) (s5_odp hL₁ hL₂ ho)
   have dr' : (M 0 0 : ℝ) * M 1 1 - M 0 1 * M 1 0 = 1 := by
     simpa [det_fin_two] using (by exact_mod_cast d1 : (M.det : ℝ) = 1)
   set μ := min |L₂ - L₁| |1 - L₁ * L₂|; have mn : 0 ≤ μ := by positivity
   have msq : ∀ {t : ℝ}, μ ≤ |t| → μ ^ 2 ≤ t ^ 2 :=
     fun h => sq_le_sq.mpr ((abs_of_nonneg mn).symm ▸ h)
   have hQ : μ ^ 2 ≤ s5_qf L₁ L₂ (s5_mr M) := by
     have qd : s5_qf L₁ L₂ (s5_mr M) = (L₁ * M 0 0) ^ 2 + (L₂ * M 1 1) ^ 2 + (M 0 1 : ℝ) ^ 2 +
         (L₁ * L₂ * M 1 0) ^ 2 - 2 * L₁ * L₂ := by
       dsimp [s5_qf]; linear_combination -2 * L₁ * L₂ * dr'
     by_cases h : M 0 0 ≠ 0 ∧ M 1 1 ≠ 0
     · refine (msq (min_le_left _ _)).trans ?_
       linarith [qd, mul_nonneg (sq_nonneg L₁) (z2 h.1), mul_nonneg (sq_nonneg L₂) (z2 h.2),
         sq_nonneg (M 0 1 : ℝ), sq_nonneg (L₁ * L₂ * M 1 0)]
     · have bc : M 0 1 * M 1 0 = -1 := by
         have : M 0 0 * M 1 1 = 0 := (eq_or_ne (M 0 0) 0).elim (fun a => by simp [a])
           fun a => by simp [not_not.mp fun b => h ⟨a, b⟩]
         rw [det_fin_two] at d1; omega
       refine (msq (min_le_right _ _)).trans ?_
       linarith [qd, z2 (z := M 0 1) (fun e => by simp [e] at bc), mul_nonneg (sq_nonneg (L₁ * L₂))
         (z2 (z := M 1 0) (fun e => by simp [e] at bc)), sq_nonneg (L₁ * M 0 0),
         sq_nonneg (L₂ * M 1 1)]
   refine (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
     (div_le_div_of_nonneg_right ((sqrt_sq mn).symm.trans_le (sqrt_le_sqrt hQ)) (by positivity))
     p0.le) hL₁.le).trans (s5_jen hL₁ hL₂ hp ho.1).2
 refine ⟨lst, ?_⟩; rw [s5_iil lst]; dsimp [m₀]
 rw [mul_eq_zero, or_iff_right hL₁.ne', rpow_eq_zero (by positivity) p0.ne', div_eq_zero_iff,
   or_iff_left (by positivity), min_eq_iff, abs_eq_zero, abs_eq_zero, sub_eq_zero, sub_eq_zero]
 exact ⟨fun h => h.imp And.left fun r => r.1.symm,
   fun h => h.elim (fun l => Or.inl ⟨l, by simp [l]⟩) fun r => Or.inr ⟨r.symm, by simp [r]⟩⟩
private theorem s5_bdeg_p {L₁ L₂ p : ℝ}
   (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hp : 1 ≤ p) (D : ℤ) (hD : 1 ≤ D) :
   let g₁ := flatTorusRiemannian L₁ hL₁
   let g₂ := flatTorusRiemannian L₂ hL₂
   (∃ f₀ : FlatTorus → FlatTorus,
     IsSmoothImmersion g₁ g₂ f₀ ∧ |torusDegree f₀| ≤ D ∧
     IsLeast (conformalEnergy g₁ g₂ p ''
       { f | IsSmoothImmersion g₁ g₂ f ∧ |torusDegree f| ≤ D })
       (conformalEnergy g₁ g₂ p f₀)) ∧
   ((⨅ f : { f : FlatTorus → FlatTorus // IsSmoothImmersion g₁ g₂ f ∧ |torusDegree f| ≤ D },
       conformalEnergy g₁ g₂ p f.1) = 0 ↔
     ∃ f : FlatTorus → FlatTorus,
       IsOrientationPreservingImmersion g₁ g₂ f ∧
       IsSmoothConformalImmersion g₁ g₂ f ∧ torusDegree f ≤ D) ∧
   (¬ ((∃ q : ℚ, L₂ / L₁ = (q : ℝ)) ∨ (∃ q : ℚ, L₁ * L₂ = (q : ℝ))) →
     ∃ c : ℝ, 0 < c ∧ ∀ f : FlatTorus → FlatTorus,
       IsSmoothImmersion g₁ g₂ f → |torusDegree f| ≤ D → c ≤ conformalEnergy g₁ g₂ p f) := by
 intro g₁ g₂; have p0 : 0 < p := zero_lt_one.trans_le hp
 let Q : s5_MZ → ℝ := fun M => s5_qf L₁ L₂ (s5_mr M)
 set B := Q 1 + 2 * L₁ * L₂ * D
 set cm := min (min (L₁ ^ 2) (L₂ ^ 2)) (min 1 ((L₁ * L₂) ^ 2)); have hcm : 0 < cm := by positivity
 set K : ℤ := Int.ceil (sqrt (B / cm)) + 1
 have K1 : 1 ≤ K := by linarith [Int.ceil_nonneg (sqrt_nonneg (B / cm))]
 let I := Finset.Icc (-K) K
 let S : Finset s5_MZ := (((I ×ˢ I) ×ˢ (I ×ˢ I)).image
   fun p => (![![p.1.1, p.1.2], ![p.2.1, p.2.2]] : s5_MZ)).filter fun M => M.det ≠ 0 ∧ |M.det| ≤ D
 have mS : ∀ M : s5_MZ, (∀ i j, M i j ∈ I) → M.det ≠ 0 → |M.det| ≤ D → M ∈ S := fun M h d1 d2 =>
   Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨((M 0 0, M 0 1), M 1 0, M 1 1),
     by simp [h], by ext i j; fin_cases i <;> fin_cases j <;> rfl⟩, d1, d2⟩
 have h1S : (1 : s5_MZ) ∈ S := mS 1 (fun i j => Finset.mem_Icc.mpr
   (by fin_cases i <;> fin_cases j <;> simp <;> omega)) (by simp) (by simp [hD])
 obtain ⟨M₀, MS, Mm⟩ := S.exists_min_image Q ⟨1, h1S⟩; have Md := (Finset.mem_filter.mp MS).2
 have bd : ∀ {c : ℝ} {z : ℤ}, cm ≤ c ^ 2 → (c * z) ^ 2 ≤ B → z ∈ I := fun {c z} hc hb => by
   have : (z : ℝ) ^ 2 ≤ B / cm := (le_div_iff₀ hcm).mpr
     (by linarith [(mul_le_mul_of_nonneg_right hc (sq_nonneg (z : ℝ))).trans (mul_pow c z 2 ▸ hb)])
   have : |(z : ℝ)| ≤ K := (sqrt_sq_eq_abs (z : ℝ) ▸ sqrt_le_sqrt this).trans
     ((Int.le_ceil _).trans (by dsimp [K]; push_cast; linarith))
   exact Finset.mem_Icc.mpr (abs_le.mp (by exact_mod_cast this))
 have Qg : ∀ M, M.det ≠ 0 → |M.det| ≤ D → Q M₀ ≤ Q M := fun M ne le => by
   set n := (L₁ * M 0 0) ^ 2 + (L₂ * M 1 1) ^ 2 + (M 0 1 : ℝ) ^ 2 + (L₁ * L₂ * M 1 0) ^ 2
   by_cases hN : n ≤ B
   · refine Mm M (mS M (fun i j => ?_) ne le)
     have := sq_nonneg (L₁ * M 0 0); have := sq_nonneg (L₂ * M 1 1)
     have := sq_nonneg (M 0 1 : ℝ); have := sq_nonneg (L₁ * L₂ * M 1 0)
     fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
     · exact bd (c := L₁) ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
     · exact bd (c := 1) (by rw [one_pow]; exact (min_le_right _ _).trans (min_le_left _ _))
         (by linarith)
     · exact bd (c := L₁ * L₂) ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
     · exact bd (c := L₂) ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
   · have dl : (M.det : ℝ) ≤ D := by exact_mod_cast (le_abs_self M.det).trans le
     have : Q M = n - 2 * L₁ * L₂ * M.det := by
       simp only [Q, s5_qf, n, map_apply, det_fin_two, Int.cast_sub, Int.cast_mul]; ring
     exact (Mm 1 h1S).trans (by nlinarith [mul_pos hL₁ hL₂])
 let f₀ := torusMapOfMatrix M₀
 have f0i : IsSmoothImmersion g₁ g₂ f₀ := (s5_mimm hL₁ hL₂ M₀ Md.1).1
 have f0d : torusDegree f₀ = M₀.det := by simp [f₀, torusDegree, s5_lmm]
 have f0E : conformalEnergy g₁ g₂ p f₀ = L₁ * (sqrt (Q M₀) / (sqrt 2 * L₁)) ^ p :=
   s5_men hL₁ hL₂ M₀ Md.1
 have lb : ∀ f, IsSmoothImmersion g₁ g₂ f → |torusDegree f| ≤ D →
     conformalEnergy g₁ g₂ p f₀ ≤ conformalEnergy g₁ g₂ p f := fun f hf hd => by
   obtain ⟨hn, hj⟩ := s5_jen hL₁ hL₂ hp hf; rw [f0E]
   exact (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
     (div_le_div_of_nonneg_right (sqrt_le_sqrt (Qg _ hn hd)) (by positivity)) p0.le)
     hL₁.le).trans hj
 have lst : IsLeast (conformalEnergy g₁ g₂ p ''
     { f | IsSmoothImmersion g₁ g₂ f ∧ |torusDegree f| ≤ D }) (conformalEnergy g₁ g₂ p f₀) :=
   ⟨⟨f₀, ⟨f0i, f0d ▸ Md.2⟩, rfl⟩, by rintro _ ⟨f, ⟨h1, h2⟩, rfl⟩; exact lb f h1 h2⟩
 have zf : conformalEnergy g₁ g₂ p f₀ = 0 ↔ ∃ f, IsOrientationPreservingImmersion g₁ g₂ f ∧
     IsSmoothConformalImmersion g₁ g₂ f ∧ torusDegree f ≤ D := by
   refine ⟨fun h0 => ?_, fun ⟨f, ho, ⟨_, hcf⟩, dl⟩ => ?_⟩
   · rw [f0E, mul_eq_zero, or_iff_right hL₁.ne', rpow_eq_zero (by positivity) p0.ne',
       div_eq_zero_iff, or_iff_left (by positivity),
       sqrt_eq_zero (by dsimp [Q, s5_qf]; positivity)] at h0
     exact let ⟨ho, hc⟩ := s5_mcf hL₁ hL₂ Md.1 h0
       ⟨f₀, ho, hc, f0d ▸ (le_abs_self M₀.det).trans Md.2⟩
   · have h0 : ∀ x, pointwiseDistortion g₁ g₂ f x = 0 := fun x => by
       obtain ⟨e₁, h₁, x₁⟩ := s5_cov x; obtain ⟨e₂, h₂, x₂⟩ := s5_cov (f x)
       rw [pointwiseDistortion_eq_chart g₁ g₂ ho.1.1.continuousAt h₁ x₁ h₂ x₂
         ((ho.1.2 _ _ h₁ x₁ _ h₂ x₂).1.differentiableWithinAt (by simp))]
       exact (distToCO_basic_properties (by norm_num) (s5_pd hL₁) (s5_pd hL₂)
         _ 0).2.2.2.2.2.mpr (Or.inr ⟨ho.2 x e₁ h₁ x₁ e₂ h₂ x₂, hcf x e₁ h₁ x₁ e₂ h₂ x₂⟩)
     have Ef : conformalEnergy g₁ g₂ p f = 0 := by simp [conformalEnergy, h0, zero_rpow p0.ne']
     exact le_antisymm (Ef ▸ lb f ho.1 ((abs_of_pos (s5_odp hL₁ hL₂ ho)).symm ▸ dl))
       (by rw [f0E]; positivity)
 refine ⟨⟨f₀, f0i, f0d ▸ Md.2, lst⟩, (s5_iil lst).symm ▸ zf, fun no =>
   ⟨conformalEnergy g₁ g₂ p f₀, lt_of_le_of_ne (by rw [f0E]; positivity) fun h0 => by
     obtain ⟨f, -, hc, -⟩ := zf.mp h0.symm
     exact no ((s5_conf_iff_p hL₁ hL₂).2.2.mp ⟨f, hc⟩), lb⟩⟩
end

/-- Standard flat rectangular Riemannian structure `du_0^2 + L^2 du_1^2` (`L > 0`) on `FlatTorus`,
equipped with its canonical oriented local Euclidean arc-angle atlas around every `a ∈ ℝ^2`. -/
def IsFlatTorus (L : ℝ) (gT : OrientedRiemannianStructure 2 FlatTorus) : Prop :=
  0 < L ∧
    (∃ c : (Fin 2 → ℝ) → OpenPartialHomeomorph FlatTorus (HalfSpace 2),
      gT.charts = Set.range c ∧ ∀ a : Fin 2 → ℝ,
        let τ := 2 * Real.pi
        let ai := fun (b : ℝ) (z : UnitSphere 1) =>
          b + Real.arcsin (-z.1 0 * Real.sin (τ * b) + z.1 1 * Real.cos (τ * b)) / τ
        (c a).source = { x : FlatTorus |
          0 < x.1.1 0 * Real.cos (τ * a 0) + x.1.1 1 * Real.sin (τ * a 0) ∧
          0 < x.2.1 0 * Real.cos (τ * a 1) + x.2.1 1 * Real.sin (τ * a 1) } ∧
        (c a).target = { v : HalfSpace 2 | |v.1 0 - 1| < 1 / 4 ∧ |v.1 1| < 1 / 4 } ∧
        (∀ x : FlatTorus, ((c a) x).1 = ![max 0 (ai (a 0) x.1 - a 0 + 1), ai (a 1) x.2 - a 1]) ∧
        (∀ v : HalfSpace 2, (c a).symm v = torusProj ![v.1 0 - 1 + a 0, v.1 1 + a 1])) ∧
    ∀ e : OpenPartialHomeomorph FlatTorus (HalfSpace 2), ∀ v : Fin 2 → ℝ,
      gT.metric e v = Matrix.diagonal ![1, L ^ 2]
private lemma s5_pub_iff {L : ℝ} {gT : OrientedRiemannianStructure 2 FlatTorus} :
    IsFlatTorus L gT ↔ ∃ hL : 0 < L, gT = flatTorusRiemannian L hL := by
  refine ⟨fun ⟨hL, ⟨c, hc, ha⟩, hm⟩ => ⟨hL, ?_⟩,
    fun ⟨hL, h⟩ => h ▸ ⟨hL, ⟨torusChart, rfl, fun _ => ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩⟩,
      fun _ _ => rfl⟩⟩
  have hce : c = torusChart := funext fun a => OpenPartialHomeomorph.ext _ _
    (fun x => Subtype.ext ((ha a).2.2.1 x)) (ha a).2.2.2 (ha a).1
  have hch : gT.charts = (flatTorusRiemannian L hL).charts := hc.trans (hce ▸ rfl)
  have hme : gT.metric = (flatTorusRiemannian L hL).metric := funext fun e => funext fun v => hm e v
  obtain ⟨F, hFc⟩ := isCompact_univ.elim_finite_subcover
    (fun a : Fin 2 → ℝ => (torusChart a).source)
    (fun a => (torusChart a).open_source) fun x _ => by
      obtain ⟨_, ⟨a, rfl⟩, hx⟩ := (flatTorusRiemannian L hL).cover x
      exact Set.mem_iUnion.mpr ⟨a, hx⟩
  have hvol : ∀ (G : Finset (Fin 2 → ℝ)) (t : Set FlatTorus), MeasurableSet t →
      t ⊆ ⋃ a ∈ G, (torusChart a).source → gT.vol t = (flatTorusRiemannian L hL).vol t := by
    intro G; induction G using Finset.cons_induction with
    | empty => intro t _ h; rw [show t = ∅ from Set.subset_empty_iff.mp (by simpa using h)]; simp
    | cons a G haG ih =>
      intro t ht hsub
      have ho : MeasurableSet (torusChart a).source := (torusChart a).open_source.measurableSet
      have h1 : t ∩ (torusChart a).source ⊆ (torusChart a).source := Set.inter_subset_right
      have h2 : t \ (torusChart a).source ⊆ ⋃ b ∈ G, (torusChart b).source :=
        fun x ⟨hxt, hxn⟩ => by
          have := hsub hxt; simp only [Finset.mem_cons, Set.iUnion_iUnion_eq_or_left] at this
          exact this.resolve_left hxn
      have hdj : Disjoint (t ∩ (torusChart a).source) (t \ (torusChart a).source) :=
        disjoint_sdiff_self_right.mono_left Set.inter_subset_right
      rw [← Set.inter_union_sdiff t (torusChart a).source,
        MeasureTheory.measure_union hdj (ht.diff ho),
        MeasureTheory.measure_union hdj (ht.diff ho),
        gT.vol_chart (torusChart a) (by rw [hch]; exact ⟨a, rfl⟩) _ (ht.inter ho) h1,
        (flatTorusRiemannian L hL).vol_chart (torusChart a) ⟨a, rfl⟩ _ (ht.inter ho) h1, hme,
        ih _ (ht.diff ho) h2]
  have hv : gT.vol = (flatTorusRiemannian L hL).vol := MeasureTheory.Measure.ext fun s hs =>
    hvol F s hs ((Set.subset_univ s).trans hFc)
  cases gT; cases hch; cases hme; cases hv; rfl

/-- Existence, closedness, total area `L₁`, and exact rationality criterion `L₂ / L₁ ∈ ℚ ∨
L₁ * L₂ ∈ ℚ` for smooth conformal immersions between flat rectangular tori `T(L₁)` and `T(L₂)`. -/
theorem flatTorus_conformalImmersion_iff {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    (∃ g₁ : OrientedRiemannianStructure 2 FlatTorus, IsFlatTorus L₁ g₁) ∧
    ∀ g₁ g₂ : OrientedRiemannianStructure 2 FlatTorus, IsFlatTorus L₁ g₁ → IsFlatTorus L₂ g₂ →
      IsClosedManifold g₁ ∧ g₁.vol.real Set.univ = L₁ ∧
      ((∃ f : FlatTorus → FlatTorus, IsSmoothConformalImmersion g₁ g₂ f) ↔
        (∃ q : ℚ, L₂ / L₁ = (q : ℝ)) ∨ (∃ q : ℚ, L₁ * L₂ = (q : ℝ))) := by
  refine ⟨⟨flatTorusRiemannian L₁ hL₁, s5_pub_iff.mpr ⟨hL₁, rfl⟩⟩, fun g₁ g₂ h1 h2 => ?_⟩
  obtain ⟨_, rfl⟩ := s5_pub_iff.mp h1; obtain ⟨_, rfl⟩ := s5_pub_iff.mp h2
  exact s5_conf_iff_p hL₁ hL₂

/-- Universal vanishing `inf E_p = 0` over orientation-preserving smooth immersions (and over all
smooth immersions) between any two flat rectangular tori `T(L₁)` and `T(L₂)` for all `p > 0`. -/
theorem flatTorus_universal_covering_inf_zero {L₁ L₂ p : ℝ} (hp : 0 < p)
    (g₁ g₂ : OrientedRiemannianStructure 2 FlatTorus)
    (hg₁ : IsFlatTorus L₁ g₁) (hg₂ : IsFlatTorus L₂ g₂) :
    (⨅ f : { f : FlatTorus → FlatTorus // IsOrientationPreservingImmersion g₁ g₂ f },
      conformalEnergy g₁ g₂ p f.1) = 0 ∧
    (⨅ f : { f : FlatTorus → FlatTorus // IsSmoothImmersion g₁ g₂ f },
      conformalEnergy g₁ g₂ p f.1) = 0 := by
  obtain ⟨h1, rfl⟩ := s5_pub_iff.mp hg₁; obtain ⟨h2, rfl⟩ := s5_pub_iff.mp hg₂
  exact s5_univ_inf_p h1 h2 hp

/-- Two-dimensional closed-torus Pell covering disproof (`T(1) → T(√2)`, all `p > 0`): exact Pell
equation, exact exponentially decaying energy `(((√2 - 1)^k / √2)^p) → 0`, `inf_F E_p = 0`, and
nonexistence of any smooth conformal immersion `T(1) → T(√2)`. -/
theorem flatTorus_pell_disproof {p : ℝ} (hp : 0 < p) :
    (∃ g₁ g₂ : OrientedRiemannianStructure 2 FlatTorus,
      IsFlatTorus 1 g₁ ∧ IsFlatTorus (Real.sqrt 2) g₂) ∧
    ∀ g₁ g₂ : OrientedRiemannianStructure 2 FlatTorus,
      IsFlatTorus 1 g₁ → IsFlatTorus (Real.sqrt 2) g₂ →
      (∀ k : ℕ, ((pellPair k).1 : ℤ) ^ 2 - 2 * ((pellPair k).2 : ℤ) ^ 2 = (-1 : ℤ) ^ k) ∧
      (∀ k : ℕ, 1 ≤ k →
        IsOrientationPreservingImmersion g₁ g₂ (pellCovering k) ∧
        torusDegree (pellCovering k) = ((pellPair k).1 : ℤ) * ((pellPair k).2 : ℤ) ∧
        conformalEnergy g₁ g₂ p (pellCovering k) =
          ((Real.sqrt 2 - 1) ^ k / Real.sqrt 2) ^ p) ∧
      Filter.Tendsto (fun k : ℕ => conformalEnergy g₁ g₂ p (pellCovering k))
        Filter.atTop (nhds 0) ∧
      (⨅ f : { f : FlatTorus → FlatTorus // IsSmoothImmersion g₁ g₂ f },
        conformalEnergy g₁ g₂ p f.1) = 0 ∧
      ¬ ∃ f : FlatTorus → FlatTorus, IsSmoothConformalImmersion g₁ g₂ f := by
  refine ⟨⟨_, _, s5_pub_iff.mpr ⟨zero_lt_one, rfl⟩,
    s5_pub_iff.mpr ⟨Real.sqrt_pos.mpr zero_lt_two, rfl⟩⟩, fun g₁ g₂ h1 h2 => ?_⟩
  obtain ⟨_, rfl⟩ := s5_pub_iff.mp h1; obtain ⟨_, rfl⟩ := s5_pub_iff.mp h2
  exact s5_pell_p hp

/-- Exact attained minimum `L₁ (min(|L₂ - L₁|, |1 - L₁ L₂|) / (√2 L₁))^p` and rigidity of `E_p`
(`p ≥ 1`) over orientation-preserving smooth diffeomorphisms `T(L₁) → T(L₂)`. -/
theorem flatTorus_diffeo_energy_isLeast {L₁ L₂ p : ℝ} (hp : 1 ≤ p)
    (g₁ g₂ : OrientedRiemannianStructure 2 FlatTorus)
    (hg₁ : IsFlatTorus L₁ g₁) (hg₂ : IsFlatTorus L₂ g₂) :
    let m₀ := L₁ * (min |L₂ - L₁| |1 - L₁ * L₂| / (Real.sqrt 2 * L₁)) ^ p
    IsLeast (conformalEnergy g₁ g₂ p '' { f | IsSmoothOrientedDiffeo g₁ g₂ f }) m₀ ∧
    ((⨅ f : { f : FlatTorus → FlatTorus // IsSmoothOrientedDiffeo g₁ g₂ f },
        conformalEnergy g₁ g₂ p f.1) = 0 ↔ L₂ = L₁ ∨ L₁ * L₂ = 1) := by
  obtain ⟨h1, rfl⟩ := s5_pub_iff.mp hg₁; obtain ⟨h2, rfl⟩ := s5_pub_iff.mp hg₂
  exact s5_diffeo_min_p h1 h2 hp

/-- Sharp bounded-degree conformal `L^p` rigidity (`p ≥ 1`, `D ≥ 1`) on flat rectangular tori:
`E_p` attains its global minimum on `{f ∈ F : |deg f| ≤ D}`, and `inf_{|deg f| ≤ D} E_p = 0` iff
an orientation-preserving smooth conformal immersion of degree `≤ D` exists. -/
theorem flatTorus_bounded_degree_rigidity {L₁ L₂ p : ℝ} (hp : 1 ≤ p) (D : ℤ) (hD : 1 ≤ D)
    (g₁ g₂ : OrientedRiemannianStructure 2 FlatTorus)
    (hg₁ : IsFlatTorus L₁ g₁) (hg₂ : IsFlatTorus L₂ g₂) :
    (∃ f₀ : FlatTorus → FlatTorus,
      IsSmoothImmersion g₁ g₂ f₀ ∧ |torusDegree f₀| ≤ D ∧
      IsLeast (conformalEnergy g₁ g₂ p ''
        { f | IsSmoothImmersion g₁ g₂ f ∧ |torusDegree f| ≤ D })
        (conformalEnergy g₁ g₂ p f₀)) ∧
    ((⨅ f : { f : FlatTorus → FlatTorus // IsSmoothImmersion g₁ g₂ f ∧ |torusDegree f| ≤ D },
        conformalEnergy g₁ g₂ p f.1) = 0 ↔
      ∃ f : FlatTorus → FlatTorus,
        IsOrientationPreservingImmersion g₁ g₂ f ∧
        IsSmoothConformalImmersion g₁ g₂ f ∧ torusDegree f ≤ D) ∧
    (¬ ((∃ q : ℚ, L₂ / L₁ = (q : ℝ)) ∨ (∃ q : ℚ, L₁ * L₂ = (q : ℝ))) →
      ∃ c : ℝ, 0 < c ∧ ∀ f : FlatTorus → FlatTorus,
        IsSmoothImmersion g₁ g₂ f → |torusDegree f| ≤ D → c ≤ conformalEnergy g₁ g₂ p f) := by
  obtain ⟨h1, rfl⟩ := s5_pub_iff.mp hg₁; obtain ⟨h2, rfl⟩ := s5_pub_iff.mp hg₂
  exact s5_bdeg_p h1 h2 hp D hD

section
open MeasureTheory Metric Set Filter Function Real
private alias s4b_N := stereoNorthChart
private alias s4b_E := conformalEnergy
private alias s4b_ev := Filter.Eventually.of_forall
private lemma s4b_1p {x : ℝ} (h : 0 ≤ x) : 0 < 1 + x := add_pos_of_pos_of_nonneg zero_lt_one h
private alias s4b_dn := distToCO_nonneg'
private alias s4b_rn := tendsto_rpow_neg_atTop
private lemma s4b_1n {x : ℝ} (h : 0 ≤ x) : 0 ≤ 1 + x := add_nonneg zero_le_one h
private alias s4b_ob := IntegrableOn.of_bound
private alias s4b_ar := ae_restrict_mem
private alias s4b_cr := Continuous.rpow_const
private alias s4b_r1 := rpow_le_one_of_one_le_of_nonpos
private alias s4b_cc := continuous_const
private alias s4b_mc := measurable_const
private alias s4b_p1 := Matrix.PosDef.one
private alias s4b_gt := eventually_gt_atTop
private alias s4b_ge := eventually_ge_atTop
private alias s4b_bt := integral_one_add_norm_sq_rpow
private alias s4b_sm := setIntegral_mono_on
private alias s4b_nn := Real.norm_of_nonneg
private alias s4b_ml := mul_le_mul_of_nonneg_left
private alias s4b_mr := mul_le_mul_of_nonneg_right
private lemma s4b_a1 {x : ℝ} : x ≤ x + 1 := le_add_of_nonneg_right zero_le_one
open Finset (univ sum_nonneg single_le_sum mul_sum sum_congr sum_const sum_le_sum mem_univ)
open ENNReal (ofReal ofReal_lt_top ofReal_le_ofReal ofReal_mul)
open Matrix (diagonal transpose_mul transpose_one det_mul det_smul det_one det_transpose
  det_diagonal)
private noncomputable def s4b_sVol {d : ℕ}
   (gM : OrientedRiemannianStructure d (UnitSphere d)) : ℝ :=
 (2 : ℝ) ^ (-(d : ℝ)) * Real.sqrt ((gM.metric (stereoSouthChart d)
   (fun i => @ite ℝ (i.1 = 0) (Classical.propDecidable _) 1 0)).det)
private lemma s4b_exp0 (d : ℕ) :
   expShift (0 : Fin d → ℝ) = fun i => @ite ℝ (i.1 = 0) (Classical.propDecidable _) 1 0 := by
 ext i; by_cases hi : i.1 = 0 <;> simp [expShift, hi]
private lemma s4b_1 (d : ℕ) (r : ℝ) : MeasurableSet { u : Fin d → ℝ | ∑ k, u k ^ 2 < r } :=
 measurableSet_lt (Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).pow_const 2)
   s4b_mc
private lemma s4b_2 {d : ℕ} {u : Fin d → ℝ} {r : ℝ} (hr : 0 ≤ r)
   (hu : ∑ k, u k ^ 2 ≤ r ^ 2) : u ∈ closedBall (0 : Fin d → ℝ) r := by
 rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr]
 exact fun i => abs_le_of_sq_le_sq ((single_le_sum (fun _ _ => sq_nonneg _) (mem_univ i)).trans hu)
   hr
private lemma s4b_3 (d : ℕ) {r : ℝ} (hr : 0 < r) :
   volume { u : Fin d → ℝ | ∑ k, u k ^ 2 < r ^ 2 } < ⊤ :=
 lt_of_le_of_lt (measure_mono fun _ (hu : _ < r ^ 2) => s4b_2 hr.le hu.le)
   (isCompact_closedBall 0 r).measure_lt_top
private lemma s4b_4 (d : ℕ) : Continuous fun u : Fin d → ℝ => ∑ k, u k ^ 2 :=
 continuous_finsetSum _ fun k _ => (continuous_apply k).pow 2
private lemma s4b_5 {d : ℕ} {p : ℝ} (hp : 0 < p) (la : ℝ) :
   Continuous fun u : Fin d → ℝ => (la / (1 + la ^ 2 * ∑ k, u k ^ 2)) ^ p :=
 (Continuous.div s4b_cc (s4b_cc.add (s4b_cc.mul (s4b_4 d)))
   fun u => (s4b_1p (mul_nonneg (sq_nonneg la)
     (sum_nonneg fun k _ => sq_nonneg (u k)))).ne').rpow_const fun _ => Or.inr hp.le
private lemma s4b_6 {d : ℕ} (hd : 1 ≤ d) {la r : ℝ} (hl : 0 < la) (hr : 0 < r)
   (q : ℝ) : (∫ u : Fin d → ℝ in { u | ∑ k, u k ^ 2 < r ^ 2 },
       (1 + la ^ 2 * ∑ k, u k ^ 2) ^ (-q)) =
     la ^ (-(d : ℝ)) * ∫ y : Fin d → ℝ in { y | ∑ k, y k ^ 2 < (la * r) ^ 2 },
       (1 + ∑ k, y k ^ 2) ^ (-q) := by
 let φ : ℝ → ℝ := fun s => (1 + max 0 s) ^ (-q)
 have h1 := sphere_rescale_ball_integral hd hl hr (φ := φ)
   (s4b_cr (s4b_cc.add (s4b_cc.max continuous_id)) fun s =>
     Or.inl (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (le_max_left 0 s))).ne')
   (fun s => rpow_nonneg (s4b_1n (le_max_left 0 s)) _)
 refine (setIntegral_congr_fun (s4b_1 d _) fun u _ => ?_).trans (h1.trans
   (congrArg (la ^ (-(d : ℝ)) * ·) (setIntegral_congr_fun (s4b_1 d _) fun y _ => ?_)))
 · dsimp [φ]; rw [max_eq_right (mul_nonneg (sq_nonneg la) (sum_nonneg fun k _ => sq_nonneg _))]
 · dsimp [φ]; rw [max_eq_right (sum_nonneg fun k _ => sq_nonneg _)]
private lemma s4b_7 {d : ℕ} {p M r la : ℝ} (hp : 0 < p) (hr : 0 < r) (hl : 0 < la)
   {H : (Fin d → ℝ) → ℝ} (hHn : ∀ u, 0 ≤ H u)
   (hHd : ∀ u, H u ≤ M * (1 + ∑ k, u k ^ 2) ^ (p - d)) {u : Fin d → ℝ}
   (hu : r ^ 2 ≤ ∑ k, u k ^ 2) :
   (la / (1 + la ^ 2 * ∑ k, u k ^ 2)) ^ p * H u ≤
     M * (1 + r ^ (-2 : ℤ)) ^ p * la ^ (-p) * (1 + ∑ k, u k ^ 2) ^ (-(d : ℝ)) := by
 set s := ∑ k, u k ^ 2
 have hs : 0 < s := lt_of_lt_of_le (pow_pos hr 2) hu
 have h2 : la / (1 + la ^ 2 * s) ≤ la⁻¹ * s⁻¹ := by
   rw [div_le_iff₀ (by positivity), ← mul_inv, le_inv_mul_iff₀ (mul_pos hl hs)]
   linarith [show la * (la * s) = la ^ 2 * s by ring]
 have h3 : s⁻¹ ≤ (1 + r ^ (-2 : ℤ)) * (1 + s)⁻¹ := by
   rw [zpow_neg, zpow_two, ← div_eq_mul_inv, le_div_iff₀ (by linarith), inv_mul_le_iff₀ hs]
   rw [← sq]; linarith [show 1 ≤ s * (r ^ 2)⁻¹ from (le_mul_inv_iff₀ (pow_pos hr 2)).mpr
     (by rwa [one_mul])]
 have h1 : (la / (1 + la ^ 2 * s)) ^ p ≤
     la ^ (-p) * (1 + r ^ (-2 : ℤ)) ^ p * (1 + s) ^ (-p) := by
   have hb : la / (1 + la ^ 2 * s) ≤ la⁻¹ * (1 + r ^ (-2 : ℤ)) * (1 + s)⁻¹ :=
     (h2.trans (s4b_ml h3 (inv_pos.mpr hl).le)).trans_eq (by ring)
   exact (rpow_le_rpow (by positivity) hb hp.le).trans_eq (by
     rw [mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
       inv_rpow hl.le, rpow_neg hl.le, inv_rpow (by linarith), rpow_neg (by linarith)])
 calc (la / (1 + la ^ 2 * s)) ^ p * H u
     ≤ la ^ (-p) * (1 + r ^ (-2 : ℤ)) ^ p * (1 + s) ^ (-p) * (M * (1 + s) ^ (p - d)) :=
       mul_le_mul h1 (hHd u) (hHn u) (by positivity)
   _ = M * (1 + r ^ (-2 : ℤ)) ^ p * la ^ (-p) * ((1 + s) ^ (-p) * (1 + s) ^ (p - d)) := by ring
   _ = _ := by rw [← rpow_add (by linarith)]; congr 2; ring
private lemma s4b_8 {d : ℕ} (hd : 1 ≤ d)
   (gM : OrientedRiemannianStructure d (UnitSphere d)) (hat : s3_hasStereo d gM)
   {F : (Fin d → ℝ) → ℝ} (hFc : Continuous F) {q : UnitSphere d → ℝ}
   (hq : ∀ x, x.1 0 ≠ 1 → q x = F (rawSouth x)) : AEStronglyMeasurable q gM.vol := by
 have hrs : ContinuousOn (rawSouth (d := d)) { x | x.1 0 ≠ 1 } :=
   continuousOn_pi.mpr fun i => ContinuousOn.div
     ((continuous_apply i.succ).comp continuous_subtype_val).continuousOn
     (s4b_cc.sub ((continuous_apply 0).comp continuous_subtype_val)).continuousOn
     fun _ (hx : _ ≠ 1) => sub_ne_zero.mpr (Ne.symm hx)
 have heN : s4b_N d ∈ gM.charts := by rw [hat]; exact Or.inr rfl
 have hres : gM.vol.restrict { x : UnitSphere d | x.1 0 ≠ 1 } = gM.vol := by
   refine Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr ?_)
   have hs : ({ x : UnitSphere d | x.1 0 ≠ 1 }ᶜ : Set (UnitSphere d)) = {northPole d} := by
     ext x; simp [unitSphere_eq_northPole_iff]
   change gM.vol ({ x : UnitSphere d | x.1 0 ≠ 1 }ᶜ) = 0
   rw [hs, gM.vol_chart _ heN {northPole d} (measurableSet_singleton _) fun x hx => by
     rw [mem_singleton_iff.mp hx]; exact show (northPole d).1 0 ≠ -1 by simp [northPole]; norm_num]
   have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩; simp [measure_singleton]
 rw [← hres]
 exact ((hFc.comp_continuousOn hrs).congr hq).aestronglyMeasurable
   (isOpen_ne_fun ((continuous_apply 0).comp continuous_subtype_val)
     s4b_cc).measurableSet
private lemma s4b_9 {d : ℕ} (hd : 2 ≤ d) {p la : ℝ} (hp : 0 < p) (hlam : 0 < la)
   (gM : OrientedRiemannianStructure d (UnitSphere d)) (hat : s3_hasStereo d gM) :
   let GS := fun u : Fin d → ℝ =>
     (expShiftJac u).transpose * gM.metric (stereoSouthChart d) (expShift u) * expShiftJac u
   let H : (Fin d → ℝ) → ℝ := fun u => (2 * distToCO (GS u) 1 1) ^ p * sqrt ((GS u).det)
   Continuous H ∧ (∀ u, 0 ≤ H u) ∧
   (∀ u, 2 * distToCO (GS u) 1 1 =
     (1 + ∑ k, u k ^ 2) * pointwiseDistortion gM (roundSphere d hd) id (southPt u)) ∧
   H 0 = pointwiseDistortion gM (roundSphere d hd) id (southPole d) ^ p *
     ((2 : ℝ) ^ (d : ℝ) * s4b_sVol gM) ∧
   0 < s4b_sVol gM ∧
   (∃ M : ℝ, 0 < M ∧ ∀ u, H u ≤ M * (1 + ∑ k, u k ^ 2) ^ (p - d)) ∧
   s4b_E gM (roundSphere d hd) p (mobiusDilation d la) =
     ∫ u, (la / (1 + la ^ 2 * ∑ k, u k ^ 2)) ^ p * H u := by
 intro GS H; have hd1 : 1 ≤ d := by omega
 have heS : stereoSouthChart d ∈ gM.charts := by rw [hat]; exact Or.inl rfl
 have heN : s4b_N d ∈ gM.charts := by rw [hat]; exact Or.inr rfl
 have hGS := rawMetric_props hd1 gM hat (stereoSouthChart d) heS
 have hGN := rawMetric_props hd1 gM hat (s4b_N d) heN
 let GN := fun w : Fin d → ℝ =>
   (expShiftJac w).transpose * gM.metric (s4b_N d) (expShift w) * expShiftJac w
 have hdc : Continuous fun u => distToCO (GS u) 1 1 :=
   continuous_distToCO_metric hd1 hGS.1 (fun _ => s4b_p1)
     (continuous_matrix fun i j => (hGS.2.1 i j).continuous) s4b_cc s4b_cc
 have hHc : Continuous H := ((s4b_cc.mul hdc).rpow_const fun _ => Or.inr hp.le).mul
   (continuous_sqrt.comp (Continuous.matrix_det (continuous_matrix fun i j =>
     (hGS.2.1 i j).continuous)))
 have hHn : ∀ u, 0 ≤ H u := fun u => mul_nonneg (rpow_nonneg (mul_nonneg zero_le_two
   (s4b_dn hd1 (hGS.1 u) s4b_p1 1)) _) (sqrt_nonneg _)
 have hpt : ∀ {μ : ℝ}, 0 < μ → ∀ u,
     pointwiseDistortion gM (roundSphere d hd) (mobiusDilation d μ) (southPt u) =
       μ / (1 + μ ^ 2 * ∑ k, u k ^ 2) * (2 * distToCO (GS u) 1 1) := fun {μ} hμ u => by
   have hsp := (mobiusDilation_diffeo_any hd1 hat
     (rfl : s3_hasStereo d (roundSphere d hd)) hμ).2 u
   set c := 2 / (1 + μ ^ 2 * ∑ k, u k ^ 2)
   have hc : 0 < c := div_pos zero_lt_two (s4b_1p
     (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)))
   have hsc := distToCO_mscale' hd1 (hGS.1 u) s4b_p1 1 c zero_lt_one hc (μ • 1)
   simp only [one_pow, one_smul, div_one] at hsc
   rw [hsp, (roundSphere_rawMetric_eq hd _).1, show roundRawMetric d (μ • u) = c ^ 2 • 1 by
       unfold roundRawMetric
       rw [show ∑ k, (μ • u) k ^ 2 = μ ^ 2 * ∑ k, u k ^ 2 by simp [mul_pow, ← mul_sum]]
       simp [c, div_pow]; norm_num,
     hsc, distToCO_smul' hd1 (hGS.1 u) s4b_p1 hμ 1]; dsimp [c]; ring
 have hid : ∀ u, 2 * distToCO (GS u) 1 1 =
     (1 + ∑ k, u k ^ 2) * pointwiseDistortion gM (roundSphere d hd) id (southPt u) := fun u => by
   have h1 := hpt zero_lt_one u
   rw [(mobiusDilation_charts (d := d) zero_lt_one).2.2.1, one_pow, one_mul] at h1
   have : 1 + ∑ k, u k ^ 2 ≠ 0 :=
     (s4b_1p (sum_nonneg fun _ _ => sq_nonneg _)).ne'
   rw [h1]; field_simp
 have hρ : 0 < s4b_sVol gM := by
   unfold s4b_sVol; rw [← s4b_exp0, ← hGS.2.2.2]
   exact mul_pos (by positivity) (sqrt_pos.mpr (hGS.1 0).det_pos)
 have hH0 : H 0 = pointwiseDistortion gM (roundSphere d hd) id (southPole d) ^ p *
     ((2 : ℝ) ^ (d : ℝ) * s4b_sVol gM) := by
   dsimp [H]; rw [hid 0, southPt_zero]; simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
     not_false_eq_true, zero_pow, sum_const, smul_zero, add_zero, one_mul]
   congr 1; unfold s4b_sVol; rw [← s4b_exp0, ← hGS.2.2.2, ← mul_assoc,
     ← rpow_add zero_lt_two, add_neg_cancel, rpow_zero, one_mul]
 have htr : ∀ u : Fin d → ℝ, u ≠ 0 →
     GS u = (rawInvJac u).transpose * GN (rawInvMap u) * rawInvJac u := fun u hu => by
   have hpi := rawInvMap_props hd1 hu
   have hmc := gM.metric_compat _ heS _ heN (southPt u) ⟨(rawSouth_southPt u).1, by
     rw [← hpi.2.2.2.2.2.1]; exact (rawNorth_northPt _).1⟩
   have he1 : (stereoSouthChart d (southPt u)).1 = expShift u := by
     exact congrArg expShift (rawSouth_southPt u).2
   have hev : chartRep (stereoSouthChart d) (s4b_N d) id =ᶠ[nhds (expShift u)]
       fun v => expShift (rawInvMap (logUnshift v)) :=
     eventually_of_mem (inter_mem ((isOpen_posHalfSpace d).mem_nhds (expShift_mem_pos u))
       ((contDiffAt_logUnshift (expShift_mem_pos u)).continuousAt.tendsto
         (isOpen_ne.mem_nhds (show logUnshift (expShift u) ≠ 0 by
           rwa [logUnshift_expShift])))) fun v ⟨hv, hne⟩ => by
       rw [chartRep, dif_pos (show v ∈ HalfSpace d from fun i hi => (hv i hi).le)]
       exact congrArg expShift (rawInvMap_props hd1 hne).2.2.2.1
   have hlj : localJacobian (stereoSouthChart d) (s4b_N d) id (southPt u) =
       expShiftJac (rawInvMap u) * rawInvJac u * expShiftJacInv u := by
     unfold localJacobian; rw [he1, (conjugated_fderiv_eq hev hpi.2.2.2.2.2.2.2.2.2.2.2.1).2.2,
       hpi.2.2.2.2.2.2.2.2.2.2.2.2.fderiv, LinearMap.coe_toContinuousLinearMap,
       LinearMap.toMatrix'_toLin']
   rw [he1, show (s4b_N d (southPt u)).1 = expShift (rawInvMap u) by
     exact congrArg expShift hpi.2.2.2.1, hlj] at hmc
   dsimp [GS, GN]; rw [hmc]; simp only [transpose_mul]
   have h1 := (expShiftJac_mul_inv u).2
   have h2 : (expShiftJac u).transpose * (expShiftJacInv u).transpose = 1 := by
     rw [← transpose_mul, h1, transpose_one]
   calc _ = (expShiftJac u).transpose * (expShiftJacInv u).transpose *
         ((rawInvJac u).transpose * GN (rawInvMap u) * rawInvJac u) *
         (expShiftJacInv u * expShiftJac u) := by simp only [GN, Matrix.mul_assoc]
     _ = _ := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
 have hdec : ∃ M : ℝ, 0 < M ∧ ∀ u, H u ≤ M * (1 + ∑ k, u k ^ 2) ^ (p - d) := by
   let HN : (Fin d → ℝ) → ℝ := fun w => (2 * distToCO (GN w) 1 1) ^ p * sqrt ((GN w).det)
   have hHNc : Continuous HN := ((s4b_cc.mul (continuous_distToCO_metric hd1 hGN.1
     (fun _ => s4b_p1) (continuous_matrix fun i j => (hGN.2.1 i j).continuous)
     s4b_cc s4b_cc)).rpow_const fun _ => Or.inr hp.le).mul
     (continuous_sqrt.comp (Continuous.matrix_det (continuous_matrix fun i j =>
       (hGN.2.1 i j).continuous)))
   have hHNn : ∀ w, 0 ≤ HN w := fun w => mul_nonneg (rpow_nonneg (mul_nonneg zero_le_two
     (s4b_dn hd1 (hGN.1 w) s4b_p1 1)) _) (sqrt_nonneg _)
   obtain ⟨u1, -, hu1⟩ := (isCompact_closedBall (0 : Fin d → ℝ) 1).exists_isMaxOn
     ⟨0, mem_closedBall_self zero_le_one⟩ (hHc.mul (s4b_cr
       (s4b_cc.add (s4b_4 d)) fun _ => Or.inl (add_pos_of_pos_of_nonneg
         zero_lt_one (sum_nonneg fun _ _ => sq_nonneg _)).ne')).continuousOn
   obtain ⟨w1, -, hw1⟩ := (isCompact_closedBall (0 : Fin d → ℝ) 1).exists_isMaxOn
     ⟨0, mem_closedBall_self zero_le_one⟩ hHNc.continuousOn
   set A1 := H u1 * (1 + ∑ k, u1 k ^ 2) ^ ((d : ℝ) - p) + 1
   set A2 := (HN w1 + 1) * (2 : ℝ) ^ (d : ℝ)
   have := hHNn w1
   refine ⟨max A1 A2, lt_max_of_lt_right (by positivity), fun u => ?_⟩
   set s := ∑ k, u k ^ 2
   by_cases hle : s ≤ 1
   · have hpos : 0 < 1 + s := s4b_1p (sum_nonneg fun _ _ =>
       sq_nonneg _)
     calc H u = H u * (1 + s) ^ ((d : ℝ) - p) * (1 + s) ^ (p - d) := by
           rw [mul_assoc, ← rpow_add hpos, show (d : ℝ) - p + (p - d) = 0 by ring, rpow_zero,
             mul_one]
       _ ≤ A1 * (1 + s) ^ (p - d) := s4b_mr
           ((hu1 (s4b_2 zero_le_one (by simpa using hle))).trans
             (s4b_a1)) (by positivity)
       _ ≤ _ := s4b_mr (le_max_left _ _) (by positivity)
   · have hgt : 1 < s := lt_of_not_ge hle
     have hu0 : u ≠ 0 := fun h => by simp [h, s] at hgt; linarith
     have hpi := rawInvMap_props hd1 hu0; set w := rawInvMap u
     have hpw := rawInvMap_props hd1 hpi.2.1
     have hwb : w ∈ closedBall (0 : Fin d → ℝ) 1 := s4b_2 zero_le_one
       (by rw [one_pow, hpi.1]; exact inv_le_one_of_one_le₀ hgt.le)
     have hdu : sqrt ((GS u).det) = s ^ (-(d : ℝ)) * sqrt ((GN w).det) := by
       rw [htr u hu0, det_mul, det_mul, det_transpose, hpi.2.2.2.2.2.2.2.2.2.1,
         show s ^ (-(d : ℝ)) * (GN w).det * s ^ (-(d : ℝ)) =
           (s ^ (-(d : ℝ))) ^ 2 * (GN w).det by ring,
         sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
     have hcu : distToCO (GS u) 1 1 = s * distToCO (GN w) 1 1 := by
       have hJi : rawInvJac w * rawInvJac u = 1 := by
         dsimp only [rawInvJac, w]
         rw [hpi.1, inv_inv, Matrix.smul_mul, Matrix.mul_smul, hpi.2.2.2.2.2.2.2.2.1,
           smul_smul, mul_inv_cancel₀ (by linarith : s ≠ 0), one_smul]
       have hci := distToCO_chart_invariant (G := GS u) (H := 1) hpw.2.2.2.2.2.2.2.2.2.2.1
         (by rw [hpw.2.2.2.2.2.2.2.1]; exact zero_lt_one) 1
       rw [show (rawInvJac w).transpose * GS u * rawInvJac w = GN w by
           rw [htr u hu0]
           calc _ = (rawInvJac u * rawInvJac w).transpose * GN w *
                 (rawInvJac u * rawInvJac w) := by
                 simp [w, transpose_mul, Matrix.mul_assoc]
             _ = GN w := by rw [mul_eq_one_comm.mpr hJi, transpose_one, Matrix.one_mul,
               Matrix.mul_one],
         Matrix.mul_one, hpw.2.2.2.2.2.2.1, Matrix.mul_one,
         Matrix.inv_eq_left_inv hpw.2.2.2.2.2.2.1] at hci
       rw [← hci, show (rawInvOrth w).transpose * rawInvJac w = s • 1 by
         simp [rawInvJac, w, s, hpi.1, inv_inv, hpw.2.2.2.2.2.2.1],
         distToCO_smul' hd1 (hGN.1 w) s4b_p1 (by linarith : 0 < s) 1]
     have hsc : s ^ (p - d) ≤ (2 : ℝ) ^ (d : ℝ) * (1 + s) ^ (p - d) := by
       by_cases hpd : 0 ≤ p - d
       · exact (rpow_le_rpow (by linarith) (by linarith) hpd).trans
           (le_mul_of_one_le_left (by positivity) (one_le_rpow one_le_two (by positivity)))
       · exact (rpow_le_rpow_of_nonpos (by linarith) (show (1 + s) / 2 ≤ s by linarith)
           (le_of_not_ge hpd)).trans ((by rw [div_eq_mul_inv, mul_rpow (by linarith) (by norm_num),
             inv_rpow zero_le_two, ← rpow_neg zero_le_two, neg_sub, mul_comm] :
             _ = (2 : ℝ) ^ ((d : ℝ) - p) * (1 + s) ^ (p - d)).trans_le
           (s4b_mr (rpow_le_rpow_of_exponent_le one_le_two (by linarith))
             (by positivity)))
     have hHu : H u = s ^ (p - d) * HN w := by
       dsimp [H, HN]; rw [hcu, hdu, show 2 * (s * distToCO (GN w) 1 1) =
         s * (2 * distToCO (GN w) 1 1) by ring, mul_rpow (by linarith) (mul_nonneg zero_le_two
         (s4b_dn hd1 (hGN.1 w) s4b_p1 1)),
         show s ^ p * (2 * distToCO (GN w) 1 1) ^ p * (s ^ (-(d : ℝ)) * sqrt ((GN w).det)) =
           s ^ p * s ^ (-(d : ℝ)) * HN w by dsimp [HN]; ring,
         ← rpow_add (by linarith), sub_eq_add_neg]
     rw [hHu]
     refine (mul_le_mul hsc ((hw1 hwb).trans (s4b_a1)) (hHNn w)
       (mul_nonneg (by positivity) (rpow_nonneg (by linarith) _))).trans ?_
     rw [show (2 : ℝ) ^ (d : ℝ) * (1 + s) ^ (p - d) * (HN w1 + 1) = A2 * (1 + s) ^ (p - d) by
       dsimp [A2]; ring]
     exact s4b_mr (le_max_right _ _) (rpow_nonneg (by linarith) _)
 refine ⟨hHc, hHn, hid, hH0, hρ, hdec, ?_⟩
 unfold s4b_E conformalEnergy
 rw [sphere_integral_eq_rawSouth hd1 gM hat (s4b_8 hd1 gM hat
   (F := fun u => (la / (1 + la ^ 2 * ∑ k, u k ^ 2) * (2 * distToCO (GS u) 1 1)) ^ p)
   ((((s4b_5 zero_lt_one la).congr fun _ => rpow_one _).mul
     (s4b_cc.mul hdc)).rpow_const fun _ => Or.inr hp.le) fun x hx => by
     conv_lhs => rw [← southPt_rawSouth hx]
     rw [hpt hlam])]
 exact integral_congr_ae (s4b_ev fun u => by
   dsimp [H]; rw [hpt hlam u, mul_rpow (by positivity) (mul_nonneg zero_le_two
     (s4b_dn hd1 (hGS.1 u) s4b_p1 1)), mul_assoc])
private theorem s4b_rp {d : ℕ} (hd : 2 ≤ d) :
   (roundSphere d hd).vol.real Set.univ =
     2 * Real.pi ^ (((d : ℝ) + 1) / 2) / Real.Gamma (((d : ℝ) + 1) / 2) ∧
   s4b_sVol (roundSphere d hd) = 1 := by
 have hd1 : 1 ≤ d := by omega
 refine ⟨?_, ?_⟩
 · rw [show (roundSphere d hd).vol.real univ = ∫ _ : UnitSphere d, (1 : ℝ) ∂(roundSphere d hd).vol
     by simp, sphere_integral_eq_rawSouth hd1 (roundSphere d hd) rfl aestronglyMeasurable_const]
   simp_rw [show ∀ u : Fin d → ℝ, (1 : ℝ) * sqrt (((expShiftJac u).transpose *
       (roundSphere d hd).metric (stereoSouthChart d) (expShift u) * expShiftJac u).det) =
       (2 : ℝ) ^ (d : ℝ) * (1 + ∑ k, u k ^ 2) ^ (-(d : ℝ)) from fun u => by
     have hp : 0 < 1 + ∑ k, u k ^ 2 :=
       s4b_1p (sum_nonneg fun _ _ => sq_nonneg _)
     rw [one_mul, (roundSphere_rawMetric_eq hd u).1]
     simp only [roundRawMetric, det_smul, Fintype.card_fin, det_one, mul_one]
     rw [show (4 / (1 + ∑ k, u k ^ 2) ^ 2) ^ d = ((2 / (1 + ∑ k, u k ^ 2)) ^ d) ^ 2 by
         rw [div_pow, div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm d 2,
           show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul],
       sqrt_sq (by positivity), div_pow, div_eq_mul_inv, ← rpow_natCast 2,
       ← rpow_natCast (1 + _), ← rpow_neg hp.le]]
   rw [integral_const_mul, (s4b_bt hd1).2.1, ← mul_div_assoc, ← mul_assoc,
     ← rpow_add zero_lt_two, show (d : ℝ) + (1 - d) = 1 by ring, rpow_one]
 · unfold s4b_sVol; rw [← s4b_exp0]
   have h0 := (roundSphere_rawMetric_eq hd 0).1
   rw [show expShiftJac (0 : Fin d → ℝ) = 1 by
       ext i j; by_cases h : i = j
       · subst h; simp [expShiftJac]
       · simp [expShiftJac, h], transpose_one, Matrix.one_mul, Matrix.mul_one,
     show roundRawMetric d 0 = (4 : ℝ) • 1 by simp [roundRawMetric]] at h0
   rw [h0, det_smul, Fintype.card_fin, det_one, mul_one,
     show (4 : ℝ) ^ d = ((2 : ℝ) ^ d) ^ 2 by rw [← pow_mul, mul_comm d 2, pow_mul]; norm_num,
     sqrt_sq (pow_nonneg zero_le_two d), ← rpow_natCast, ← rpow_add zero_lt_two,
     neg_add_cancel, rpow_zero]
private theorem s4b_sp {d : ℕ} (hd : 2 ≤ d)
   (gM : OrientedRiemannianStructure d (UnitSphere d)) (hatlas : s3_hasStereo d gM) :
   let δS := pointwiseDistortion gM (roundSphere d hd) id (southPole d)
   let ρS := s4b_sVol gM
   (∀ p : ℝ, (d : ℝ) / 2 < p →
     Filter.Tendsto
       (fun la : ℝ => la ^ ((d : ℝ) - p) *
         s4b_E gM (roundSphere d hd) p (mobiusDilation d la))
       Filter.atTop
       (nhds (((2 : ℝ) ^ (d : ℝ) * Real.pi ^ ((d : ℝ) / 2) *
         Real.Gamma (p - (d : ℝ) / 2) / Real.Gamma p) * δS ^ p * ρS))) ∧
   Filter.Tendsto
     (fun la : ℝ => s4b_E gM (roundSphere d hd) (d : ℝ) (mobiusDilation d la))
     Filter.atTop
     (nhds (δS ^ (d : ℝ) * ρS * (roundSphere d hd).vol.real Set.univ)) := by
 intro δS ρS; have hd1 : 1 ≤ d := by omega
 have hmain : ∀ p : ℝ, (d : ℝ) / 2 < p → Tendsto (fun la : ℝ => la ^ ((d : ℝ) - p) *
     s4b_E gM (roundSphere d hd) p (mobiusDilation d la)) atTop
     (nhds ((2 : ℝ) ^ (d : ℝ) * Real.pi ^ ((d : ℝ) / 2) * Gamma (p - (d : ℝ) / 2) / Gamma p *
       δS ^ p * ρS)) := fun p hp => by
   have hp0 : 0 < p := lt_of_le_of_lt (by positivity) hp
   obtain ⟨hHc, hHn, -, hH0, -, ⟨M, hMp, hHd⟩, _⟩ := s4b_9 hd hp0 zero_lt_one gM hatlas
   set GS := fun u : Fin d → ℝ =>
     (expShiftJac u).transpose * gM.metric (stereoSouthChart d) (expShift u) * expShiftJac u
   set H : (Fin d → ℝ) → ℝ := fun u => (2 * distToCO (GS u) 1 1) ^ p * sqrt ((GS u).det)
   have hresc : ∀ la : ℝ, 1 ≤ la → la ^ ((d : ℝ) - p) *
       s4b_E gM (roundSphere d hd) p (mobiusDilation d la) =
       ∫ y, (1 + ∑ k, y k ^ 2) ^ (-p) * H (la⁻¹ • y) := fun la hlam => by
     have hl0 : 0 < la := lt_of_lt_of_le zero_lt_one hlam
     have hcv := integral_comp_smul_fin (d := d) (inv_pos.mpr hl0)
       (fun u : Fin d → ℝ => (la / (1 + la ^ 2 * ∑ k, u k ^ 2)) ^ p * H u)
     change la ^ ((d : ℝ) - p) * _ = _
     rw [(s4b_9 hd hp0 hl0 gM hatlas).2.2.2.2.2.2, show
       (∫ u : Fin d → ℝ, (la / (1 + la ^ 2 * ∑ k, u k ^ 2)) ^ p * H u) = la ^ (-(d : ℝ)) *
         ∫ y : Fin d → ℝ, (la / (1 + la ^ 2 * ∑ k, (la⁻¹ • y) k ^ 2)) ^ p * H (la⁻¹ • y) by
         rw [hcv, ← mul_assoc, inv_rpow hl0.le, ← rpow_neg hl0.le, neg_neg, ← rpow_add hl0,
           neg_add_cancel, rpow_zero, one_mul],
       ← integral_const_mul, ← integral_const_mul]
     refine integral_congr_ae (s4b_ev fun y => ?_)
     have hpos : 0 < 1 + ∑ k, y k ^ 2 :=
       s4b_1p (sum_nonneg fun _ _ => sq_nonneg _)
     dsimp only []; rw [show la ^ 2 * ∑ k, (la⁻¹ • y) k ^ 2 = ∑ k, y k ^ 2 by
       simp [mul_pow, ← mul_sum, ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_pos hl0 2).ne'],
       div_eq_mul_inv, mul_rpow hl0.le (inv_pos.mpr hpos).le, inv_rpow hpos.le, ← rpow_neg hpos.le]
     rw [show la ^ ((d : ℝ) - p) * (la ^ (-(d : ℝ)) * (la ^ p * (1 + ∑ k, y k ^ 2) ^ (-p) *
         H (la⁻¹ • y))) = (la ^ ((d : ℝ) - p) * (la ^ (-(d : ℝ)) * la ^ p)) *
         ((1 + ∑ k, y k ^ 2) ^ (-p) * H (la⁻¹ • y)) by ring,
       ← rpow_add hl0, ← rpow_add hl0, show (d : ℝ) - p + (-(d : ℝ) + p) = 0 by ring, rpow_zero,
       one_mul]
   set q := min p d
   have hq : (d : ℝ) / 2 < q := lt_min hp (by
     linarith [show (0 : ℝ) < d from Nat.cast_pos.mpr (by omega)])
   have hdct : Tendsto (fun la : ℝ => ∫ y : Fin d → ℝ,
       (1 + ∑ k, y k ^ 2) ^ (-p) * H (la⁻¹ • y)) atTop
       (nhds (∫ y : Fin d → ℝ, (1 + ∑ k, y k ^ 2) ^ (-p) * H 0)) :=
     tendsto_integral_filter_of_dominated_convergence (fun y => M * (1 + ∑ k, y k ^ 2) ^ (-q))
       (s4b_ev fun la => ((s4b_cr
         (s4b_cc.add (s4b_4 d)) fun _ => Or.inl (add_pos_of_pos_of_nonneg
           zero_lt_one (sum_nonneg fun _ _ => sq_nonneg _)).ne').mul
         (hHc.comp (continuous_id.const_smul la⁻¹))).aestronglyMeasurable)
       ((s4b_ge (1 : ℝ)).mono fun la hlam => s4b_ev fun y => by
         set s := ∑ k, y k ^ 2; have hs : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
         rw [s4b_nn (mul_nonneg (rpow_nonneg (by linarith) _) (hHn _))]
         have hls : ∑ k, (la⁻¹ • y) k ^ 2 = (la ^ 2)⁻¹ * s := by
           simp [mul_pow, ← mul_sum, inv_pow, s]
         have : (la ^ 2)⁻¹ * s ≤ s :=
           mul_le_of_le_one_left hs (inv_le_one_of_one_le₀ (one_le_pow₀ hlam))
         have hHle : H (la⁻¹ • y) ≤ M * (1 + s) ^ (p - q) :=
           (hHd _).trans (s4b_ml (by
             rw [hls]; by_cases hpd : p ≤ d
             · simp only [q, min_eq_left hpd, sub_self, rpow_zero]
               exact s4b_r1 (le_add_of_nonneg_right (by positivity))
                 (by linarith)
             · simp only [q, min_eq_right (le_of_not_ge hpd)]
               exact rpow_le_rpow (by positivity) (by linarith) (by linarith)) hMp.le)
         exact (s4b_ml hHle (rpow_nonneg (by linarith) _)).trans_eq (by
           rw [show (1 + s) ^ (-p) * (M * (1 + s) ^ (p - q)) =
             M * ((1 + s) ^ (-p) * (1 + s) ^ (p - q)) by ring, ← rpow_add (by linarith)]
           congr 2; ring))
       (((s4b_bt hd1).1 q hq).1.const_mul M)
       (s4b_ev fun y => Tendsto.const_mul _ (hHc.continuousAt.tendsto.comp
         (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const y)))
   rw [show (2 : ℝ) ^ (d : ℝ) * Real.pi ^ ((d : ℝ) / 2) * Gamma (p - (d : ℝ) / 2) / Gamma p *
       δS ^ p * ρS = ∫ y : Fin d → ℝ, (1 + ∑ k, y k ^ 2) ^ (-p) * H 0 by
     rw [integral_mul_const, ((s4b_bt hd1).1 p hp).2, hH0]
     dsimp [δS, ρS]; ring]
   exact hdct.congr' ((s4b_ge 1).mono fun la hlam => (hresc la hlam).symm)
 refine ⟨hmain, ?_⟩
 have hdg : (d : ℝ) / 2 < d := by linarith [show (0 : ℝ) < d from Nat.cast_pos.mpr (by omega)]
 have hsp := hmain d hdg; simp only [sub_self, rpow_zero, one_mul] at hsp
 have hb := s4b_bt hd1
 rwa [show (2 : ℝ) ^ (d : ℝ) * Real.pi ^ ((d : ℝ) / 2) * Gamma ((d : ℝ) - d / 2) / Gamma d *
     δS ^ (d : ℝ) * ρS = δS ^ (d : ℝ) * ρS * (roundSphere d hd).vol.real univ by
   rw [show (2 : ℝ) ^ (d : ℝ) * Real.pi ^ ((d : ℝ) / 2) * Gamma ((d : ℝ) - d / 2) / Gamma d =
       (2 : ℝ) ^ (d : ℝ) * (Real.pi ^ ((d : ℝ) / 2) * Gamma ((d : ℝ) - d / 2) / Gamma d) by ring,
     (hb.1 d hdg).2.symm.trans hb.2.1, (s4b_rp hd).1, ← mul_div_assoc,
     ← mul_assoc,
     ← rpow_add zero_lt_two, show (d : ℝ) + (1 - d) = 1 by ring, rpow_one]; ring] at hsp
private theorem s4b_cp {d : ℕ} (hd : 2 ≤ d)
   (gM : OrientedRiemannianStructure d (UnitSphere d)) (hatlas : s3_hasStereo d gM) :
   let δS := pointwiseDistortion gM (roundSphere d hd) id (southPole d)
   let ρS := s4b_sVol gM
   Filter.Tendsto
     (fun la : ℝ => (la ^ ((d : ℝ) / 2) / Real.log la) *
       s4b_E gM (roundSphere d hd) ((d : ℝ) / 2) (mobiusDilation d la))
     Filter.atTop
     (nhds (((2 : ℝ) ^ ((d : ℝ) + 1) * Real.pi ^ ((d : ℝ) / 2) /
       Real.Gamma ((d : ℝ) / 2)) * δS ^ ((d : ℝ) / 2) * ρS)) := by
 intro δS ρS; have hd1 : 1 ≤ d := by omega
 set p := (d : ℝ) / 2; have hp0 : 0 < p := by dsimp [p]; positivity
 have hdg : (d : ℝ) / 2 < d := by dsimp [p] at hp0; linarith
 obtain ⟨hHc, hHn, -, hH0, -, ⟨M, hMp, hHd⟩, _⟩ := s4b_9 hd hp0 zero_lt_one gM hatlas
 set GS := fun u : Fin d → ℝ =>
   (expShiftJac u).transpose * gM.metric (stereoSouthChart d) (expShift u) * expShiftJac u
 set H : (Fin d → ℝ) → ℝ := fun u => (2 * distToCO (GS u) 1 1) ^ p * sqrt ((GS u).det)
 set L0 := 2 * Real.pi ^ p / Gamma p
 have hL0 : 0 < L0 := div_pos (by positivity) (Gamma_pos_of_pos hp0)
 rw [show (2 : ℝ) ^ ((d : ℝ) + 1) * Real.pi ^ p / Gamma p * δS ^ p * ρS = L0 * H 0 by
   rw [hH0]; dsimp [L0, δS, ρS]; rw [rpow_add zero_lt_two, rpow_one]; ring]
 refine Metric.tendsto_atTop.mpr fun ε hε => ?_
 set η := ε / (4 * (L0 + 1)); have hη : 0 < η := by positivity
 obtain ⟨δ₀, hδ₀, hHcl⟩ := Metric.continuousAt_iff.mp hHc.continuousAt η hη
 set δ := min (1 / 2) (δ₀ / 2); have hδ : 0 < δ := by positivity
 have hHb : ∀ u : Fin d → ℝ, ∑ k, u k ^ 2 < δ ^ 2 → |H u - H 0| ≤ η := fun u hu =>
   (Real.dist_eq (H u) (H 0) ▸ hHcl (lt_of_le_of_lt (mem_closedBall.mp
     (s4b_2 hδ.le hu.le)) (by linarith [min_le_right (1 / 2) (δ₀ / 2)]))).le
 let Bδ : Set (Fin d → ℝ) := { u | ∑ k, u k ^ 2 < δ ^ 2 }
 have hBm : MeasurableSet Bδ := s4b_1 d _
 set Cδ := M * (1 + δ ^ (-2 : ℤ)) ^ p
 have hiD := ((s4b_bt hd1).1 d hdg).1.const_mul Cδ
 have htb : ∀ {la : ℝ}, 0 < la → ∀ {u : Fin d → ℝ}, δ ^ 2 ≤ ∑ k, u k ^ 2 →
     la ^ p * ((la / (1 + la ^ 2 * ∑ k, u k ^ 2)) ^ p * H u) ≤
       Cδ * (1 + ∑ k, u k ^ 2) ^ (-(d : ℝ)) := fun {la} hl {u} hu =>
   (s4b_ml (s4b_7 hp0 hδ hl hHn hHd hu) (by positivity)).trans_eq (by
     dsimp [Cδ]; rw [show la ^ p * (M * (1 + δ ^ (-2 : ℤ)) ^ p * la ^ (-p) *
         (1 + ∑ k, u k ^ 2) ^ (-(d : ℝ))) = (la ^ p * la ^ (-p)) *
         (M * (1 + δ ^ (-2 : ℤ)) ^ p * (1 + ∑ k, u k ^ 2) ^ (-(d : ℝ))) by ring,
       ← rpow_add hl, add_neg_cancel, rpow_zero, one_mul])
 set K := (∫ u : Fin d → ℝ, Cδ * (1 + ∑ k, u k ^ 2) ^ (-(d : ℝ))) + 1
 have hKp : 0 < K := add_pos_of_nonneg_of_pos (integral_nonneg fun _ =>
   mul_nonneg (by positivity) (rpow_nonneg (s4b_1n
     (sum_nonneg fun _ _ => sq_nonneg _)) _)) zero_lt_one
 have hIlim : Tendsto (fun la : ℝ => (log la)⁻¹ *
     ∫ y : Fin d → ℝ in { y | ∑ k, y k ^ 2 < (la * δ) ^ 2 }, (1 + ∑ k, y k ^ 2) ^ (-p))
     atTop (nhds L0) := by
   have hr : Tendsto (fun la : ℝ => log (la * δ) / log la) atTop (nhds 1) := by
     have h1 : Tendsto (fun la : ℝ => 1 + log δ * (log la)⁻¹) atTop (nhds (1 + log δ * 0)) :=
       tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp tendsto_log_atTop).const_mul _)
     simp only [mul_zero, add_zero] at h1
     exact h1.congr' ((s4b_gt 1).mono fun la hl => by
       dsimp only []; rw [log_mul (zero_lt_one.trans hl).ne' hδ.ne', add_div,
         div_self (log_pos hl).ne', div_eq_mul_inv])
   simpa [one_mul] using (hr.mul ((s4b_bt hd1).2.2.comp
     (Tendsto.atTop_mul_const hδ tendsto_id))).congr'
       ((s4b_gt (max 1 (2 / δ))).mono fun la hl => by
         have := (log_pos (lt_of_le_of_lt (le_max_left _ _) hl)).ne'
         have := (log_pos (show 1 < la * δ by
           linarith [(div_lt_iff₀ hδ).mp (lt_of_le_of_lt (le_max_right _ _) hl)])).ne'
         dsimp only [Function.comp, id_eq, p]; field_simp)
 obtain ⟨Λ₁, hΛ₁⟩ := Metric.tendsto_atTop.mp hIlim (min 1 (ε / (4 * (H 0 + 1))))
   (lt_min zero_lt_one (div_pos hε (mul_pos (by norm_num)
     (add_pos_of_nonneg_of_pos (hHn 0) zero_lt_one))))
 refine ⟨max 2 (max Λ₁ (exp (4 * K / ε + 1))), fun la hlam => ?_⟩
 have hl2 : 2 ≤ la := (le_max_left _ _).trans hlam; have hl0 : 0 < la := by linarith
 have hlp : 0 < log la := log_pos (by linarith)
 have hIcl := hΛ₁ la ((le_max_left _ _).trans ((le_max_right _ _).trans hlam))
 rw [Real.dist_eq] at hIcl
 set Il := (log la)⁻¹ * ∫ y : Fin d → ℝ in { y | ∑ k, y k ^ 2 < (la * δ) ^ 2 },
   (1 + ∑ k, y k ^ 2) ^ (-p)
 have hIle : Il ≤ L0 + 1 := by linarith [(abs_lt.mp (hIcl.trans_le (min_le_left _ _))).2]
 have hts : (log la)⁻¹ * K < ε / 4 := by
   have hge : 4 * K / ε + 1 ≤ log la := (log_exp _).symm.trans_le (log_le_log (exp_pos _)
     ((le_max_right _ _).trans ((le_max_right _ _).trans hlam)))
   rw [inv_mul_eq_div, div_lt_iff₀ hlp]
   linarith [(div_lt_iff₀ hε).mp (show 4 * K / ε < log la by linarith)]
 let kfn : (Fin d → ℝ) → ℝ := fun u => la ^ p * (la / (1 + la ^ 2 * ∑ k, u k ^ 2)) ^ p
 let g : (Fin d → ℝ) → ℝ := fun u => la ^ p * ((la / (1 + la ^ 2 * ∑ k, u k ^ 2)) ^ p * H u)
 have hkc : Continuous kfn := s4b_cc.mul (s4b_5 hp0 la)
 have hgc : Continuous g := s4b_cc.mul ((s4b_5 hp0 la).mul hHc)
 have hki : IntegrableOn kfn Bδ := s4b_ob (s4b_3 d hδ) hkc.aestronglyMeasurable
   (la ^ p * la ^ p) (s4b_ev fun _ => by
     rw [s4b_nn (by positivity)]
     exact s4b_ml (rpow_le_rpow (by positivity)
       (div_le_self hl0.le (le_add_of_nonneg_right (by positivity))) hp0.le) (by positivity))
 have hiB : IntegrableOn g Bδ := (hki.mul_const (H 0 + η)).mono' hgc.aestronglyMeasurable
   ((s4b_ar hBm).mono fun u hu => by
     rw [s4b_nn (mul_nonneg (by positivity) (mul_nonneg (by positivity) (hHn u)))]
     dsimp only [g, kfn]; rw [← mul_assoc]
     exact s4b_ml (by linarith [(abs_le.mp (hHb u hu)).2]) (by positivity))
 have hiC : IntegrableOn g Bδᶜ := hiD.integrableOn.mono' hgc.aestronglyMeasurable
   ((s4b_ar hBm.compl).mono fun u hu =>
     (s4b_nn (mul_nonneg (by positivity)
       (mul_nonneg (by positivity) (hHn u)))).trans_le (htb hl0 (le_of_not_gt hu)))
 have hgi : Integrable g := by
   have h := hiB.union hiC; rwa [union_compl_self, integrableOn_univ] at h
 have hkint : (log la)⁻¹ * ∫ u in Bδ, kfn u = Il := by
   rw [show (∫ u in Bδ, kfn u) = la ^ (d : ℝ) * ∫ u in Bδ,
       (1 + la ^ 2 * ∑ k, u k ^ 2) ^ (-p) by
     rw [← integral_const_mul]; refine setIntegral_congr_fun hBm fun u _ => ?_
     dsimp [kfn]; rw [div_eq_mul_inv, mul_rpow hl0.le (by positivity), inv_rpow (by positivity),
       rpow_neg (by positivity), ← mul_assoc, ← rpow_add hl0,
       show p + p = d by dsimp [p]; ring],
     s4b_6 hd1 hl0 hδ p, ← mul_assoc (la ^ (d : ℝ)), ← rpow_add hl0,
     add_neg_cancel, rpow_zero, one_mul]
 have hBe : |(log la)⁻¹ * (∫ u in Bδ, g u) - Il * H 0| ≤ ε / 4 := by
   rw [← hkint, mul_assoc, ← integral_mul_const, ← mul_sub,
     ← integral_sub hiB (hki.mul_const (H 0)), abs_mul, abs_of_pos (inv_pos.mpr hlp)]
   have hs : |∫ u in Bδ, (g u - kfn u * H 0)| ≤ η * ∫ u in Bδ, kfn u :=
     (norm_integral_le_integral_norm _).trans ((s4b_sm
       (hiB.sub (hki.mul_const (H 0))).norm (hki.mul_const η) hBm fun u hu => by
         have hkp : 0 < kfn u := by dsimp [kfn]; positivity
         have heq : g u - kfn u * H 0 = kfn u * (H u - H 0) := by dsimp [g, kfn]; ring
         change ‖g u - kfn u * H 0‖ ≤ kfn u * η
         rw [heq, Real.norm_eq_abs, abs_mul, abs_of_pos hkp]
         exact s4b_ml (hHb u hu) hkp.le).trans_eq
       (by rw [integral_mul_const, mul_comm]))
   have hηe : η * (L0 + 1) = ε / 4 := by
     dsimp [η]; rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (by positivity)]
   calc (log la)⁻¹ * |∫ u in Bδ, _| ≤ (log la)⁻¹ * (η * ∫ u in Bδ, kfn u) :=
         s4b_ml hs (inv_pos.mpr hlp).le
     _ = η * Il := by rw [← hkint]; ring
     _ ≤ ε / 4 := hηe ▸ s4b_ml hIle hη.le
 have hCe : |(log la)⁻¹ * ∫ u in Bδᶜ, g u| < ε / 4 := by
   rw [abs_of_nonneg (mul_nonneg (inv_pos.mpr hlp).le (setIntegral_nonneg hBm.compl fun u _ =>
     mul_nonneg (by positivity) (mul_nonneg (by positivity) (hHn u))))]
   refine (s4b_ml ?_ (inv_pos.mpr hlp).le).trans_lt hts
   exact (s4b_sm hiC hiD.integrableOn hBm.compl fun _ hu =>
     htb hl0 (le_of_not_gt hu)).trans ((setIntegral_le_integral hiD
       (s4b_ev fun _ =>
       mul_nonneg (by positivity) (rpow_nonneg (s4b_1n
         (sum_nonneg fun _ _ => sq_nonneg _)) _))).trans (s4b_a1))
 have hIe : |Il * H 0 - L0 * H 0| ≤ ε / 4 := by
   have h0n := hHn 0; rw [← sub_mul, abs_mul, abs_of_nonneg h0n]
   exact (mul_le_mul (hIcl.trans_le (min_le_right _ _)).le (by linarith : H 0 ≤ H 0 + 1) h0n
     (div_nonneg hε.le (by linarith))).trans_eq
     (by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (by linarith)])
 rw [Real.dist_eq]; change |la ^ p / log la * _ - L0 * H 0| < ε
 rw [(s4b_9 hd hp0 hl0 gM hatlas).2.2.2.2.2.2, div_eq_mul_inv, mul_comm (la ^ p),
   mul_assoc, ← integral_const_mul, ← integral_add_compl hBm hgi, mul_add]
 have htr : |(log la)⁻¹ * (∫ u in Bδ, g u) + (log la)⁻¹ * (∫ u in Bδᶜ, g u) - L0 * H 0| ≤
     |(log la)⁻¹ * (∫ u in Bδ, g u) - Il * H 0| + |Il * H 0 - L0 * H 0| +
       |(log la)⁻¹ * ∫ u in Bδᶜ, g u| := by
   rw [show (log la)⁻¹ * (∫ u in Bδ, g u) + (log la)⁻¹ * (∫ u in Bδᶜ, g u) - L0 * H 0 =
     ((log la)⁻¹ * (∫ u in Bδ, g u) - Il * H 0) + (Il * H 0 - L0 * H 0) +
       (log la)⁻¹ * ∫ u in Bδᶜ, g u by ring]
   exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
 linarith
private theorem s4b_bp {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
   (hp0 : 0 < p) (hp : p < (d : ℝ) / 2)
   (gM : OrientedRiemannianStructure d (UnitSphere d)) (hatlas : s3_hasStereo d gM) :
   Filter.Tendsto
     (fun la : ℝ => la ^ p *
       s4b_E gM (roundSphere d hd) p (mobiusDilation d la))
     Filter.atTop
     (nhds (∫ x : UnitSphere d,
       (2 / (1 + x.1 0)) ^ p *
         pointwiseDistortion gM (roundSphere d hd) id x ^ p ∂gM.vol)) := by
 have hd1 : 1 ≤ d := by omega
 have heS : stereoSouthChart d ∈ gM.charts := by rw [hatlas]; exact Or.inl rfl
 have hGS := rawMetric_props hd1 gM hatlas (stereoSouthChart d) heS
 obtain ⟨hHc, hHn, hid, -, -, ⟨M, hMp, hHd⟩, _⟩ := s4b_9 hd hp0 zero_lt_one gM hatlas
 set GS := fun u : Fin d → ℝ =>
   (expShiftJac u).transpose * gM.metric (stereoSouthChart d) (expShift u) * expShiftJac u
 set H : (Fin d → ℝ) → ℝ := fun u => (2 * distToCO (GS u) 1 1) ^ p * sqrt ((GS u).det)
 have hnz : ∀ᵐ u : Fin d → ℝ, u ≠ 0 := by
   have : Nonempty (Fin d) := ⟨⟨0, hd1⟩⟩; rw [ae_iff]; simp [measure_singleton (0 : Fin d → ℝ)]
 have hdom : Integrable fun u : Fin d → ℝ =>
     (∑ k, u k ^ 2) ^ (-p) * M * (1 + ∑ k, u k ^ 2) ^ (p - d) := by
   let B1 : Set (Fin d → ℝ) := { u | ∑ k, u k ^ 2 < 1 }
   have hms : Measurable fun u : Fin d → ℝ => ∑ k, u k ^ 2 :=
     Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).pow_const 2
   have hm : AEStronglyMeasurable
       (fun u : Fin d → ℝ => (∑ k, u k ^ 2) ^ (-p) * M * (1 + ∑ k, u k ^ 2) ^ (p - d)) volume :=
     (((hms.pow_const (-p)).mul_const M).mul
       ((s4b_mc.add hms).pow_const _)).aestronglyMeasurable
   have hiC : IntegrableOn (fun u => (∑ k, u k ^ 2) ^ (-p) * M * (1 + ∑ k, u k ^ 2) ^ (p - d))
       B1ᶜ := (((s4b_bt hd1).1 (d - p) (by linarith)).1.const_mul
       M).integrableOn.mono' hm.restrict
       ((s4b_ar (s4b_1 d 1).compl).mono fun u hu => by
         have hs1 : 1 ≤ ∑ k, u k ^ 2 := le_of_not_gt hu
         rw [s4b_nn (mul_nonneg (mul_nonneg (rpow_nonneg (by linarith) _) hMp.le)
           (rpow_nonneg (by linarith) _)), show -((d : ℝ) - p) = p - d by ring]
         exact (s4b_mr (s4b_mr
           (s4b_r1 hs1 (by linarith)) hMp.le)
           (rpow_nonneg (by linarith) _)).trans_eq (by ring))
   have hiB : IntegrableOn (fun u => (∑ k, u k ^ 2) ^ (-p) * M * (1 + ∑ k, u k ^ 2) ^ (p - d))
       B1 := by
     refine ⟨hm.restrict, (hasFiniteIntegral_iff_ofReal (s4b_ev fun _ =>
       mul_nonneg (mul_nonneg (rpow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) _) hMp.le)
         (rpow_nonneg (s4b_1n (sum_nonneg fun _ _ => sq_nonneg _)) _))).mpr ?_⟩
     obtain ⟨Cs, -, hCs⟩ := subcritical_ball_integral_le hd1 (show 0 < 2 * p by linarith)
       (show 2 * p < d by linarith)
     have hmon : ∀ n : ℕ, (∫⁻ u in B1, ofReal (((2 : ℝ) ^ (-(2 * (n : ℝ))) + ∑ k, u k ^ 2) ^
         (-p))) ≤ ofReal Cs := fun n => by
       set a := (2 : ℝ) ^ (n : ℝ)
       have ha : 1 ≤ a := one_le_rpow one_le_two (Nat.cast_nonneg n)
       have ha0 : 0 < a := zero_lt_one.trans_le ha
       have hi_n : IntegrableOn
           (fun u : Fin d → ℝ => ((2 : ℝ) ^ (-(2 * (n : ℝ))) + ∑ k, u k ^ 2) ^ (-p)) B1 :=
         s4b_ob (by simpa using s4b_3 d zero_lt_one)
           (s4b_cr (s4b_cc.add (s4b_4 d)) fun _ =>
             Or.inl (add_pos_of_pos_of_nonneg (by positivity)
               (sum_nonneg fun _ _ => sq_nonneg _)).ne').aestronglyMeasurable
           (((2 : ℝ) ^ (-(2 * (n : ℝ)))) ^ (-p)) (s4b_ev fun _ =>
             (s4b_nn (by positivity)).trans_le (rpow_le_rpow_of_nonpos
               (by positivity) (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))
               (by linarith)))
       rw [← ofReal_integral_eq_lintegral_ofReal hi_n
         (s4b_ev fun _ => by positivity)]
       refine ofReal_le_ofReal ?_
       have hai : (a ^ 2)⁻¹ = (2 : ℝ) ^ (-(2 * (n : ℝ))) := by
         dsimp [a]; rw [← rpow_natCast, ← rpow_mul zero_le_two, ← rpow_neg zero_le_two]
         congr 1; ring
       simp_rw [show ∀ u : Fin d → ℝ, ((2 : ℝ) ^ (-(2 * (n : ℝ))) + ∑ k, u k ^ 2) ^ (-p) =
           a ^ (2 * p) * (1 + a ^ 2 * ∑ k, u k ^ 2) ^ (-p) from fun u => by
         rw [← hai, show (a ^ 2)⁻¹ + ∑ k, u k ^ 2 = (a ^ 2)⁻¹ * (1 + a ^ 2 * ∑ k, u k ^ 2) by
             rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ (pow_pos ha0 2).ne',
               one_mul],
           mul_rpow (by positivity) (by positivity), inv_rpow (sq_nonneg a), ← rpow_natCast a,
           ← rpow_mul ha0.le, ← rpow_neg ha0.le]; congr 2; ring]
       have hr1 := s4b_6 hd1 ha0 zero_lt_one p; simp only [one_pow, mul_one] at hr1
       rw [integral_const_mul, hr1, show -p = -(2 * p / 2) by ring]
       exact (s4b_ml (s4b_ml (hCs a ha) (by positivity))
         (by positivity)).trans_eq (by
         rw [show a ^ (2 * p) * (a ^ (-(d : ℝ)) * (Cs * a ^ ((d : ℝ) - 2 * p))) =
           Cs * (a ^ (2 * p) * a ^ (-(d : ℝ)) * a ^ ((d : ℝ) - 2 * p)) by ring,
           ← rpow_add ha0, ← rpow_add ha0, show 2 * p + -(d : ℝ) + ((d : ℝ) - 2 * p) = 0 by ring,
           rpow_zero, mul_one])
     have hft : (∫⁻ u in B1, ofReal ((∑ k, u k ^ 2) ^ (-p))) ≤ ofReal Cs := by
       have hlc : (∫⁻ u in B1, ofReal ((∑ k, u k ^ 2) ^ (-p))) = ∫⁻ u in B1, liminf
           (fun n : ℕ => ofReal (((2 : ℝ) ^ (-(2 * (n : ℝ))) + ∑ k, u k ^ 2) ^ (-p))) atTop :=
         lintegral_congr_ae ((ae_restrict_of_ae hnz).mono fun u hu => by
         have h2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(2 * (n : ℝ)))) atTop (nhds 0) := by
           rw [show (fun n : ℕ => (2 : ℝ) ^ (-(2 * (n : ℝ)))) = fun n : ℕ => (1 / 4 : ℝ) ^ n by
             ext n; rw [show -(2 * (n : ℝ)) = (-2 : ℝ) * n by ring, rpow_mul zero_le_two,
               rpow_natCast]; norm_num]
           exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
         have h3 := (h2.add_const (∑ k, u k ^ 2)).rpow_const (p := -p)
           (Or.inl (by rw [zero_add]; exact (normSq_pos_of_ne_zero hu).ne'))
         rw [zero_add] at h3
         exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h3).liminf_eq.symm)
       rw [hlc]
       exact (lintegral_liminf_le fun _ => ENNReal.measurable_ofReal.comp
         ((s4b_mc.add hms).pow_const _)).trans
         (liminf_le_of_frequently_le' (Filter.Frequently.of_forall hmon))
     refine ((lintegral_mono_ae ((ae_restrict_of_ae hnz).mono fun u hu => ?_)).trans
       ((lintegral_const_mul (ofReal M)
         (ENNReal.measurable_ofReal.comp (hms.pow_const _))).trans_le
         (mul_le_mul_right hft _))).trans_lt (ENNReal.mul_lt_top ofReal_lt_top ofReal_lt_top)
     have := normSq_pos_of_ne_zero hu
     change _ ≤ ofReal M * ofReal ((∑ k, u k ^ 2) ^ (-p))
     rw [← ofReal_mul hMp.le]; refine ofReal_le_ofReal ?_
     exact (s4b_ml (s4b_r1 (by linarith) (by linarith))
       (by positivity)).trans_eq (by ring)
   have h := hiB.union hiC; rwa [union_compl_self, integrableOn_univ] at h
 have hdct : Tendsto (fun la : ℝ => ∫ u, la ^ p * ((la / (1 + la ^ 2 * ∑ k, u k ^ 2)) ^ p *
     H u)) atTop (nhds (∫ u, (∑ k, u k ^ 2) ^ (-p) * H u)) :=
   tendsto_integral_filter_of_dominated_convergence _
     (s4b_ev fun la => (s4b_cc.mul
       ((s4b_5 hp0 la).mul hHc)).aestronglyMeasurable)
     ((s4b_ge 1).mono fun la hlam => hnz.mono fun u hu => by
       have hl0 : 0 < la := zero_lt_one.trans_le hlam; have hs := normSq_pos_of_ne_zero hu
       rw [s4b_nn (mul_nonneg (by positivity)
         (mul_nonneg (by positivity) (hHn u))), ← mul_assoc,
         ← mul_rpow hl0.le (by positivity)]
       have h1 : (la * (la / (1 + la ^ 2 * ∑ k, u k ^ 2))) ^ p ≤ (∑ k, u k ^ 2) ^ (-p) := by
         rw [rpow_neg hs.le, ← inv_rpow hs.le]; refine rpow_le_rpow (by positivity) ?_ hp0.le
         rw [show la * (la / (1 + la ^ 2 * ∑ k, u k ^ 2)) =
           la ^ 2 / (1 + la ^ 2 * ∑ k, u k ^ 2) by ring, div_le_iff₀ (by positivity),
           inv_mul_eq_div, le_div_iff₀ hs]; linarith
       exact (mul_le_mul h1 (hHd u) (hHn u) (by positivity)).trans_eq (by ring))
     hdom (hnz.mono fun u hu => by
       set s := ∑ k, u k ^ 2; have hs : 0 < s := normSq_pos_of_ne_zero hu
       have hr : Tendsto (fun la : ℝ => la ^ 2 / (1 + la ^ 2 * s)) atTop (nhds s⁻¹) := by
         have h1 : Tendsto (fun la : ℝ => ((la ^ 2)⁻¹ + s)⁻¹) atTop (nhds (0 + s)⁻¹) :=
           ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))).add_const s).inv₀
             (by linarith)
         rw [zero_add] at h1
         exact h1.congr' ((s4b_gt 0).mono fun la hl => by
           dsimp only []; rw [inv_eq_one_div (la ^ 2), div_add' _ _ _ (pow_pos hl 2).ne',
             inv_div, mul_comm s])
       rw [rpow_neg hs.le, ← inv_rpow hs.le]
       exact ((hr.rpow_const (Or.inr hp0.le)).mul_const (H u)).congr'
         ((s4b_gt 0).mono fun la hl => by
           dsimp only []; rw [show la ^ 2 / (1 + la ^ 2 * s) =
             la * (la / (1 + la ^ 2 * s)) by ring, mul_rpow hl.le (by positivity),
             mul_assoc]))
 have hmR : AEStronglyMeasurable (fun x : UnitSphere d => (2 / (1 + x.1 0)) ^ p *
     pointwiseDistortion gM (roundSphere d hd) id x ^ p) gM.vol :=
   ((s4b_mc.div (s4b_mc.add
     ((measurable_pi_apply 0).comp continuous_subtype_val.measurable))).pow_const
     p).aestronglyMeasurable.mul (s4b_8 hd1 gM hatlas ((Continuous.div
       (s4b_cc.mul (continuous_distToCO_metric hd1 hGS.1 (fun _ => s4b_p1)
         (continuous_matrix fun i j => (hGS.2.1 i j).continuous) s4b_cc
         s4b_cc)) (s4b_cc.add (s4b_4 d)) fun _ =>
       (s4b_1p (sum_nonneg fun _ _ => sq_nonneg _)).ne').rpow_const
       fun _ => Or.inr hp0.le) fun x hx => by
         conv_lhs => rw [← southPt_rawSouth hx]
         congr 1; exact (eq_div_iff (s4b_1p
           (sum_nonneg fun _ _ => sq_nonneg _)).ne').mpr
           (by rw [mul_comm]; exact (hid (rawSouth x)).symm))
 rw [sphere_integral_eq_rawSouth hd1 gM hatlas hmR,
   integral_congr_ae (hnz.mono fun u hu => show _ = (∑ k, u k ^ 2) ^ (-p) * H u by
     set s := ∑ k, u k ^ 2; have hs : 0 < s := normSq_pos_of_ne_zero hu
     have h1s : 0 < 1 + s := by linarith
     have hx0 : 2 / (1 + (southPt u).1 0) = (1 + s) / s := by
       change 2 / (1 + (s - 1) / (1 + s)) = (1 + s) / s
       rw [one_add_div h1s.ne', show 1 + s + (s - 1) = 2 * s by ring, div_div_eq_mul_div,
         mul_div_mul_left _ _ two_ne_zero]
     dsimp [H]; rw [hx0, hid u, mul_rpow h1s.le (nonneg_of_mul_nonneg_right
       (hid u ▸ mul_nonneg zero_le_two (s4b_dn hd1 (hGS.1 u) s4b_p1 1)) h1s),
       div_eq_mul_inv, mul_rpow h1s.le (inv_pos.mpr hs).le, inv_rpow hs.le, rpow_neg hs.le]; ring)]
 exact hdct.congr' ((s4b_gt 0).mono fun la hl => by
   dsimp only []; rw [(s4b_9 hd hp0 hl gM hatlas).2.2.2.2.2.2, ← integral_const_mul])
private theorem s4b_ip {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p)
   (gM : OrientedRiemannianStructure d (UnitSphere d)) (hatlas : s3_hasStereo d gM) :
   let δS := pointwiseDistortion gM (roundSphere d hd) id (southPole d)
   (Filter.Tendsto
       (fun la : ℝ => s4b_E gM (roundSphere d hd) p (mobiusDilation d la))
       Filter.atTop (nhds 0) ↔
     p < (d : ℝ) ∨ δS = 0) ∧
   ((d : ℝ) < p → 0 < δS →
     Filter.Tendsto
       (fun la : ℝ => s4b_E gM (roundSphere d hd) p (mobiusDilation d la))
       Filter.atTop Filter.atTop) := by
 intro δS; have hd1 : 1 ≤ d := by omega
 have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
 have hdg : (d : ℝ) / 2 < d := by linarith
 obtain ⟨hHc, hHn, hid, -, hρ, ⟨M, hMp, hHd⟩, _⟩ := s4b_9 hd hp zero_lt_one gM hatlas
 have hδn : 0 ≤ δS := by
   have := hid 0; rw [southPt_zero] at this
   have heS : stereoSouthChart d ∈ gM.charts := by rw [hatlas]; exact Or.inl rfl
   have h0 := s4b_dn hd1 ((rawMetric_props hd1 gM hatlas _ heS).1 0) s4b_p1 1
   simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const,
     smul_zero, add_zero, one_mul] at this; dsimp [δS]; linarith
 have hdiv : (d : ℝ) < p → 0 < δS → Tendsto
     (fun la : ℝ => s4b_E gM (roundSphere d hd) p (mobiusDilation d la))
     atTop atTop := fun hpd hδp => by
   have hp2 : (d : ℝ) / 2 < p := by linarith
   refine ((tendsto_rpow_atTop (sub_pos.mpr hpd)).atTop_mul_pos
     (mul_pos (mul_pos (div_pos (mul_pos (by positivity) (Gamma_pos_of_pos (sub_pos.mpr hp2)))
       (Gamma_pos_of_pos hp)) (rpow_pos_of_pos hδp p)) hρ)
     ((s4b_sp hd gM hatlas).1 p hp2)).congr'
     ((s4b_gt 0).mono fun la hl => by
       rw [← mul_assoc, ← rpow_add hl, show p - d + ((d : ℝ) - p) = 0 by ring, rpow_zero,
         one_mul])
 have hsub0 : p < d → Tendsto
     (fun la : ℝ => s4b_E gM (roundSphere d hd) p (mobiusDilation d la))
     atTop (nhds 0) := fun hlt => by
   rcases lt_trichotomy p ((d : ℝ) / 2) with hs | rfl | hs
   · have h0 := (s4b_rn hp).mul (s4b_bp hd hp hs gM hatlas)
     rw [zero_mul] at h0; exact h0.congr' ((s4b_gt 0).mono fun la hl => by
       rw [← mul_assoc, ← rpow_add hl, neg_add_cancel, rpow_zero, one_mul])
   · have h0 := (tendsto_log_div_rpow_pos (show 0 < (d : ℝ) / 2 by positivity)).mul
       (s4b_cp hd gM hatlas)
     rw [zero_mul] at h0; exact h0.congr' ((s4b_gt 1).mono fun la hl => by
       have := (log_pos hl).ne'; have : la ^ ((d : ℝ) / 2) ≠ 0 := by positivity
       rw [← mul_assoc]; field_simp)
   · have h0 := (s4b_rn (sub_pos.mpr hlt)).mul
       ((s4b_sp hd gM hatlas).1 p hs)
     rw [zero_mul] at h0; exact h0.congr' ((s4b_gt 0).mono fun la hl => by
       rw [← mul_assoc, ← rpow_add hl, show -((d : ℝ) - p) + ((d : ℝ) - p) = 0 by ring,
         rpow_zero, one_mul])
 refine ⟨⟨fun ht0 => ?_, fun hc => ?_⟩, hdiv⟩
 · by_contra hn
   have hδp : 0 < δS := lt_of_le_of_ne hδn (Ne.symm fun h => hn (Or.inr h))
   rcases eq_or_lt_of_le (le_of_not_gt fun h => hn (Or.inl h)) with rfl | hgt
   · have hv : 0 < (roundSphere d hd).vol.real univ := by
       rw [(s4b_rp hd).1]
       exact div_pos (by positivity) (Gamma_pos_of_pos (by positivity))
     linarith [tendsto_nhds_unique ht0 (s4b_sp hd gM hatlas).2,
       mul_pos (mul_pos (rpow_pos_of_pos hδp d) hρ) hv]
   · obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp (Filter.tendsto_atTop.mp (hdiv hgt hδp) 1)
     obtain ⟨L₂, hL₂⟩ := Metric.tendsto_atTop.mp ht0 (1 / 2) (by norm_num)
     have h2 := hL₂ (max L₁ L₂) (le_max_right _ _); rw [Real.dist_eq, sub_zero] at h2
     linarith [hL₁ (max L₁ L₂) (le_max_left _ _), (abs_lt.mp h2).2]
 · rcases hc with hlt | hδ0
   · exact hsub0 hlt
   · rcases lt_or_ge p d with hlt | hge
     · exact hsub0 hlt
     · have heS : stereoSouthChart d ∈ gM.charts := by rw [hatlas]; exact Or.inl rfl
       set GS := fun u : Fin d → ℝ =>
         (expShiftJac u).transpose * gM.metric (stereoSouthChart d) (expShift u) * expShiftJac u
       have hGS := rawMetric_props hd1 gM hatlas (stereoSouthChart d) heS
       have hd0 : distToCO (GS 0) 1 1 = 0 := by
         have := hid 0; rw [southPt_zero, show pointwiseDistortion gM (roundSphere d hd) id
           (southPole d) = 0 from hδ0, mul_zero] at this; linarith
       obtain ⟨-, c₀, hc₀, hGS0⟩ := ((distToCO_zero_iff' hd1 (hGS.1 0) s4b_p1 1).mp
         hd0).resolve_left fun h => by
           have : Nonempty (Fin d) := ⟨⟨0, hd1⟩⟩; simpa using congrArg Matrix.det h
       have hGS0e : GS 0 = c₀⁻¹ ^ 2 • 1 := by
         simp only [transpose_one, Matrix.one_mul] at hGS0
         have h := congrArg ((c₀⁻¹ ^ 2 : ℝ) • ·) hGS0.symm
         rwa [smul_smul, ← mul_pow, inv_mul_cancel₀ hc₀.ne', one_pow, one_smul] at h
       have hPeq : posDefRpow (hGS.1 0) (1 / 2) = c₀⁻¹ • 1 := by
         let hH0 := (hGS.1 0).1
         let Q : Matrix (Fin d) (Fin d) ℝ :=
           Matrix.of fun i j => (hH0.eigenvectorUnitary : Matrix _ _ ℝ) i j
         have hQ2 : Q * Q.transpose = 1 := Unitary.coe_mul_star_self hH0.eigenvectorUnitary
         have hQ1 : Q.transpose * Q = 1 := mul_eq_one_comm.mpr hQ2
         have hsp : GS 0 = Q * diagonal hH0.eigenvalues * Q.transpose := by
           have h := hH0.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h
           have hq : (hH0.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) = Q := rfl
           simpa only [hq, Matrix.star_eq_conjTranspose,
             Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
             Function.id_comp] using h
         have heig : ∀ k, hH0.eigenvalues k = c₀⁻¹ ^ 2 := fun k => by
           have h := congrArg (fun X => (Q.transpose * X * Q) k k) (hsp.symm.trans hGS0e)
           have hl : Q.transpose * (Q * diagonal hH0.eigenvalues * Q.transpose) * Q =
               diagonal hH0.eigenvalues := by
             calc _ = (Q.transpose * Q) * diagonal hH0.eigenvalues * (Q.transpose * Q) := by
                   simp only [Matrix.mul_assoc]
               _ = _ := by rw [hQ1, Matrix.one_mul, Matrix.mul_one]
           rw [hl, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ1] at h; simpa using h
         change Q * diagonal (fun k => hH0.eigenvalues k ^ (1 / 2 : ℝ)) * Q.transpose = _
         rw [show diagonal (fun k => hH0.eigenvalues k ^ (1 / 2 : ℝ)) = c₀⁻¹ • 1 by
           ext i j; by_cases hij : i = j
           · subst hij; rw [Matrix.diagonal_apply_eq, heig i, ← sqrt_eq_rpow,
               sqrt_sq (inv_pos.mpr hc₀).le]; simp
           · simp [hij], Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ2]
       obtain ⟨r₁, C₁, hr₁, -, hC₁, hlip⟩ := distToCO_lipschitz_at_whitened hd1 hGS.1 hGS.2.1
       have hlip1 : ∀ u : Fin d → ℝ, ∑ k, u k ^ 2 ≤ r₁ ^ 2 →
           2 * distToCO (GS u) 1 1 ≤ 2 * c₀ * C₁ * sqrt (∑ k, u k ^ 2) := fun u hu => by
         have h := hlip u hu
         rw [hPeq, distToCO_smul' hd1 (hGS.1 u) s4b_p1 (inv_pos.mpr hc₀) 1] at h
         have hm := s4b_ml h (show 0 ≤ 2 * c₀ by positivity)
         rwa [← mul_assoc, mul_assoc 2, mul_inv_cancel₀ hc₀.ne', mul_one,
           ← mul_assoc] at hm
       obtain ⟨ud, -, hud⟩ := (isCompact_closedBall (0 : Fin d → ℝ) r₁).exists_isMaxOn
         ⟨0, mem_closedBall_self hr₁.le⟩ (continuous_sqrt.comp (Continuous.matrix_det
           (continuous_matrix fun i j => (hGS.2.1 i j).continuous))).continuousOn
       set Cin := (sqrt ((GS ud).det) + 1) * (2 * c₀ * C₁) ^ p
       set Cout := M * (1 + r₁ ^ (-2 : ℤ)) ^ p
       have hit := ((s4b_bt hd1).1 d hdg).1
       set It := ∫ u : Fin d → ℝ, (1 + ∑ k, u k ^ 2) ^ (-(d : ℝ))
       have hbd : ∀ la : ℝ, 2 ≤ la →
           s4b_E gM (roundSphere d hd) p (mobiusDilation d la) ≤
             Cin * la ^ (-(d : ℝ)) * (∫ y : Fin d → ℝ in { y | ∑ k, y k ^ 2 < (la * r₁) ^ 2 },
               (1 + ∑ k, y k ^ 2) ^ (-(p / 2))) + Cout * It * la ^ (-p) := fun la hlam => by
         have hl0 : 0 < la := by linarith
         rw [(s4b_9 hd hp hl0 gM hatlas).2.2.2.2.2.2]
         let Br : Set (Fin d → ℝ) := { u | ∑ k, u k ^ 2 < r₁ ^ 2 }
         have hBm : MeasurableSet Br := s4b_1 d _
         let φ : (Fin d → ℝ) → ℝ := fun u => (la / (1 + la ^ 2 * ∑ k, u k ^ 2)) ^ p *
           ((2 * distToCO (GS u) 1 1) ^ p * sqrt ((GS u).det))
         have hφc : Continuous φ := (s4b_5 hp la).mul hHc
         have hφi : ∀ u ∈ Br, φ u ≤ Cin * (1 + la ^ 2 * ∑ k, u k ^ 2) ^ (-(p / 2)) :=
           fun u hu => by
             set s := ∑ k, u k ^ 2
             have hs0 : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
             have hpos : 0 < 1 + la ^ 2 * s := by positivity
             have hs1 : la * sqrt s ≤ (1 + la ^ 2 * s) ^ (1 / 2 : ℝ) := by
               rw [← sqrt_eq_rpow, show la * sqrt s = sqrt (la ^ 2 * s) by
                 rw [sqrt_mul (sq_nonneg la), sqrt_sq hl0.le]]
               exact sqrt_le_sqrt (by linarith)
             have hfr : la * sqrt s / (1 + la ^ 2 * s) ≤ (1 + la ^ 2 * s) ^ (-(1 / 2 : ℝ)) :=
               (div_le_div_of_nonneg_right hs1 hpos.le).trans_eq (by
                 rw [div_eq_mul_inv, ← rpow_neg_one, ← rpow_add hpos]; norm_num)
             have hdn := s4b_dn hd1 (hGS.1 u) s4b_p1 1
             have hpl : (la / (1 + la ^ 2 * s)) ^ p * (2 * distToCO (GS u) 1 1) ^ p ≤
                 (2 * c₀ * C₁) ^ p * (1 + la ^ 2 * s) ^ (-(p / 2)) := by
               rw [← mul_rpow (by positivity) (by positivity)]
               have hm1 : la / (1 + la ^ 2 * s) * (2 * distToCO (GS u) 1 1) ≤
                   2 * c₀ * C₁ * (la * sqrt s / (1 + la ^ 2 * s)) :=
                 (s4b_ml (hlip1 u hu.le) (by positivity)).trans_eq (by ring)
               exact (rpow_le_rpow (by positivity) (hm1.trans (s4b_ml hfr
                 (by positivity))) hp.le).trans_eq (by
                   rw [mul_rpow (by positivity) (by positivity), ← rpow_mul hpos.le]
                   congr 2; ring)
             have hd1' : sqrt ((GS u).det) ≤ sqrt ((GS ud).det) + 1 :=
               (hud (s4b_2 hr₁.le hu.le)).trans (s4b_a1)
             calc φ u = (la / (1 + la ^ 2 * s)) ^ p * (2 * distToCO (GS u) 1 1) ^ p *
                   sqrt ((GS u).det) := by dsimp [φ]; ring
               _ ≤ (2 * c₀ * C₁) ^ p * (1 + la ^ 2 * s) ^ (-(p / 2)) *
                   (sqrt ((GS ud).det) + 1) := mul_le_mul hpl hd1' (sqrt_nonneg _) (by positivity)
               _ = Cin * (1 + la ^ 2 * s) ^ (-(p / 2)) := by dsimp [Cin]; ring
         have hmi : IntegrableOn (fun u => Cin * (1 + la ^ 2 * ∑ k, u k ^ 2) ^ (-(p / 2))) Br :=
           s4b_ob (s4b_3 d hr₁) ((s4b_cc.mul (s4b_cr
             (s4b_cc.add (s4b_cc.mul (s4b_4 d))) fun _ =>
               Or.inl (s4b_1p (mul_nonneg (sq_nonneg la)
                 (sum_nonneg fun _ _ => sq_nonneg _))).ne')).aestronglyMeasurable) Cin
             (s4b_ev fun _ => (s4b_nn (by positivity)).trans_le
               (mul_le_of_le_one_right (by positivity) (s4b_r1
                 (le_add_of_nonneg_right (by positivity)) (by linarith))))
         have hiB : IntegrableOn φ Br := hmi.mono' hφc.aestronglyMeasurable
           ((s4b_ar hBm).mono fun u hu =>
             (s4b_nn (mul_nonneg (by positivity) (hHn u))).trans_le (hφi u hu))
         have hiC : IntegrableOn φ Brᶜ := (hit.const_mul (Cout * la ^ (-p))).integrableOn.mono'
           hφc.aestronglyMeasurable ((s4b_ar hBm.compl).mono fun u hu =>
             (s4b_nn (mul_nonneg (by positivity) (hHn u))).trans_le
               (s4b_7 hp hr₁ hl0 hHn hHd (le_of_not_gt hu)))
         change (∫ u, φ u) ≤ _
         rw [← integral_add_compl hBm (by
           have h := hiB.union hiC; rwa [union_compl_self, integrableOn_univ] at h)]
         refine add_le_add ?_ ?_
         · exact (s4b_sm hiB hmi hBm hφi).trans_eq (by
             rw [integral_const_mul, s4b_6 hd1 hl0 hr₁ (p / 2), ← mul_assoc])
         · exact (s4b_sm hiC (hit.const_mul _).integrableOn hBm.compl fun _ hu =>
             s4b_7 hp hr₁ hl0 hHn hHd (le_of_not_gt hu)).trans
             ((setIntegral_le_integral (hit.const_mul _) (s4b_ev fun _ =>
               mul_nonneg (by positivity) (rpow_nonneg (s4b_1n
                 (sum_nonneg fun _ _ => sq_nonneg _)) _))).trans_eq
               (by rw [integral_const_mul]; dsimp [It]; ring))
       have hEn : ∀ la : ℝ, 0 < la →
           0 ≤ s4b_E gM (roundSphere d hd) p (mobiusDilation d la) := fun la hl => by
         rw [(s4b_9 hd hp hl gM hatlas).2.2.2.2.2.2]
         exact integral_nonneg fun u => mul_nonneg (by positivity) (hHn u)
       rcases eq_or_lt_of_le hge with rfl | hgt
       · refine squeeze_zero' ((s4b_gt 0).mono hEn) ((s4b_ge 2).mono hbd)
           ?_
         have hlg : Tendsto (fun la : ℝ => Cin * (la ^ (-(d : ℝ)) * log (la * r₁)))
             atTop (nhds 0) := by
           have h1 := ((tendsto_log_div_rpow_pos hdp).comp
             (Tendsto.atTop_mul_const hr₁ tendsto_id)).const_mul (Cin * r₁ ^ (d : ℝ))
           simp only [mul_zero] at h1
           exact h1.congr' ((s4b_gt 0).mono fun la hl => by
             dsimp [Function.comp]; rw [mul_rpow hl.le hr₁.le, rpow_neg hl.le, div_eq_mul_inv,
               mul_inv, show Cin * r₁ ^ (d : ℝ) * (log (la * r₁) * ((la ^ (d : ℝ))⁻¹ *
                 (r₁ ^ (d : ℝ))⁻¹)) = Cin * ((la ^ (d : ℝ))⁻¹ * log (la * r₁)) *
                 (r₁ ^ (d : ℝ) * (r₁ ^ (d : ℝ))⁻¹) by ring,
               mul_inv_cancel₀ (by positivity), mul_one])
         have ht1 : Tendsto (fun la : ℝ => Cin * la ^ (-(d : ℝ)) *
             ∫ y : Fin d → ℝ in { y | ∑ k, y k ^ 2 < (la * r₁) ^ 2 },
               (1 + ∑ k, y k ^ 2) ^ (-((d : ℝ) / 2))) atTop (nhds 0) := by
           simpa using (hlg.mul ((s4b_bt hd1).2.2.comp
             (Tendsto.atTop_mul_const hr₁ tendsto_id))).congr'
             ((s4b_gt (2 / r₁)).mono fun la hl => by
               have hl0 : 0 < la := (div_pos zero_lt_two hr₁).trans hl
               have hln := (log_pos (show 1 < la * r₁ by linarith [(div_lt_iff₀ hr₁).mp hl])).ne'
               dsimp only [Function.comp, id_eq]; rw [rpow_neg hl0.le, rpow_natCast]
               field_simp)
         simpa using ht1.add (by simpa using (s4b_rn hdp).const_mul (Cout * It))
       · have hib := ((s4b_bt hd1).1 (p / 2) (by linarith)).1
         set Ib := ∫ y : Fin d → ℝ, (1 + ∑ k, y k ^ 2) ^ (-(p / 2))
         refine squeeze_zero' ((s4b_gt 0).mono hEn)
           ((s4b_ge 2).mono fun la hlam => (hbd la hlam).trans
             (add_le_add (s4b_ml (setIntegral_le_integral hib
               (s4b_ev fun _ => rpow_nonneg (s4b_1n
                 (sum_nonneg fun _ _ => sq_nonneg _)) _)) (by positivity)) le_rfl)) ?_
         have h1 := ((s4b_rn hdp).const_mul (Cin * Ib)).add
           ((s4b_rn hp).const_mul (Cout * It))
         simp only [mul_zero, add_zero] at h1; exact h1.congr fun _ => by ring
private theorem s4b_dp {d : ℕ} (hd : 3 ≤ d) :
   let gM := deformedSphere d hd
   let gN := roundSphere d (Nat.le_of_succ_le hd)
   pointwiseDistortion gM gN id (southPole d) =
     Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) / 2 ∧
   s4b_sVol gM = 2 ∧
   ∀ p : ℝ, (d : ℝ) < p →
     Filter.Tendsto (fun la : ℝ => s4b_E gM gN p (mobiusDilation d la))
       Filter.atTop Filter.atTop := by
 intro gM gN; have hd2 : 2 ≤ d := Nat.le_of_succ_le hd; have hd1 : 1 ≤ d := by omega
 have hd3 : (3 : ℝ) ≤ d := Nat.cast_le.mpr hd
 have hdp : (0 : ℝ) < d := by linarith
 let i0 : Fin d := ⟨0, hd1⟩
 let D4 : Matrix (Fin d) (Fin d) ℝ := diagonal fun i => if i = i0 then 4 else 1
 have hGS0 : gM.metric (stereoSouthChart d) (expShift 0) = (4 : ℝ) • D4 := by
   have hji : expShiftJacInv (0 : Fin d → ℝ) = 1 := by
     ext a b; by_cases h : a = b
     · subst h; simp [expShiftJacInv]
     · simp [expShiftJacInv, h]
   simp only [gM, deformedSphere, mkSphereMetric, shiftMetric, logUnshift_expShift,
     hji, transpose_one, Matrix.one_mul, Matrix.mul_one, deformedRawSouth]
   have h0s : ∑ k : Fin d, (0 : Fin d → ℝ) k ^ 2 = 0 := by simp
   rw [h0s, if_pos zero_le_one]; norm_num; ext a b
   simp only [southBump, h0s, radialCutoff_eq_one (by norm_num : (0 : ℝ) ≤ 1 / 4)]
   by_cases hab : a = b
   · subst hab; by_cases ha : a = i0
     · subst ha; simp [D4]; norm_num
     · simp [D4, show a.1 ≠ 0 from fun h => ha (Fin.ext h), ha]
   · simp [D4, hab]
 have hρ : s4b_sVol gM = 2 := by
   unfold s4b_sVol; rw [← s4b_exp0, hGS0, det_smul, Fintype.card_fin,
     show D4.det = 4 by
       dsimp [D4]; rw [det_diagonal, Finset.prod_eq_single i0 (fun j _ hj => by simp [hj])
         fun h => False.elim (h (mem_univ i0))]; simp,
     show (4 : ℝ) ^ d * 4 = ((2 : ℝ) ^ d * 2) ^ 2 by
       rw [mul_pow, ← pow_mul, mul_comm d 2, pow_mul]; norm_num,
     sqrt_sq (by positivity), ← mul_assoc, ← rpow_natCast, ← rpow_add zero_lt_two,
     neg_add_cancel, rpow_zero, one_mul]
 have hδ : pointwiseDistortion gM gN id (southPole d) = sqrt (((d : ℝ) - 1) / d) / 2 := by
   rw [← (mobiusDilation_charts (d := d) zero_lt_one).2.2.1, ← southPt_zero,
     (mobiusDilation_diffeo_any hd1 (gM := gM) (gN := gN) rfl rfl zero_lt_one).2 0,
     one_smul, (roundSphere_rawMetric_eq hd2 0).1,
     show (expShiftJac 0).transpose * gM.metric (stereoSouthChart d) (expShift 0) *
       expShiftJac 0 = gM.metric (stereoSouthChart d) (expShift 0) from
       (rawMetric_props hd1 gM rfl (stereoSouthChart d) (Or.inl rfl)).2.2.2, hGS0,
     show roundRawMetric d 0 = (4 : ℝ) • 1 by simp [roundRawMetric], one_smul]
   have hsc := distToCO_mscale' hd1 (show D4.PosDef from Matrix.PosDef.diagonal fun i => by
     by_cases h : i = i0 <;> simp [h])
     s4b_p1 2 2 zero_lt_two zero_lt_two 1
   rw [show (2 : ℝ) ^ 2 = 4 by norm_num, div_self two_ne_zero, one_mul] at hsc; rw [hsc]
   let A : Matrix (Fin d) (Fin d) ℝ := diagonal fun i => if i = i0 then 1 / 2 else 1
   have hAd : 0 < A.det := by
     dsimp [A]; rw [det_diagonal, Finset.prod_eq_single i0 (fun j _ hj => by simp [hj])
       fun h => False.elim (h (mem_univ i0))]; norm_num
   have hci := distToCO_chart_invariant (G := D4) (H := 1) hAd
     (by simp : (0 : ℝ) < (1 : Matrix _ _ ℝ).det) 1
   rw [show A.transpose * D4 * A = 1 by
       ext a b; by_cases hab : a = b
       · subst hab; by_cases ha : a = i0 <;>
           simp [A, D4, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ha]; norm_num
       · simp [A, D4, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, hab],
     transpose_one, Matrix.mul_one, Matrix.mul_one, inv_one, Matrix.one_mul,
     Matrix.one_mul] at hci; rw [← hci]
   have hsum_i0 : ∀ v : ℝ, (∑ i : Fin d, if i = i0 then v else 1) = v + (d - 1) := fun v => by
     rw [← Finset.add_sum_erase _ _ (mem_univ i0), if_pos rfl,
       sum_congr rfl fun _ hx => if_neg (Finset.mem_erase.mp hx).1, sum_const,
       Finset.card_erase_of_mem (mem_univ i0), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
       mul_one, Nat.cast_sub hd1, Nat.cast_one]
   have hfr : ∑ i, ∑ j, A i j ^ 2 = (d : ℝ) - 3 / 4 := by
     simp_rw [show ∀ i : Fin d, ∑ j, A i j ^ 2 = if i = i0 then (1 / 4 : ℝ) else 1 from fun i => by
       rw [Finset.sum_eq_single i (fun j _ hj => by simp [A, Ne.symm hj])
         fun h => False.elim (h (mem_univ i))]
       (by_cases hi : i = i0 <;> simp [A, hi]); norm_num]
     rw [hsum_i0]; ring
   have hexp : ∀ (c : ℝ) (R : Matrix (Fin d) (Fin d) ℝ), R.transpose * R = 1 →
       homDist 1 1 A (c • R) ^ 2 =
         (d : ℝ) - 3 / 4 - 2 * c * Matrix.trace (A.transpose * R) + d * c ^ 2 := fun c R hR => by
     unfold homDist; rw [inv_one, Matrix.one_mul, Matrix.mul_one, sq_sqrt (by
       simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
       exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)]
     have h1 : Matrix.trace (A.transpose * A) = (d : ℝ) - 3 / 4 := by
       rw [← hfr, Finset.sum_comm]; simp [Matrix.trace, Matrix.mul_apply, sq]
     have h2 : Matrix.trace (R.transpose * A) = Matrix.trace (A.transpose * R) := by
       rw [← Matrix.trace_transpose (R.transpose * A), transpose_mul, Matrix.transpose_transpose]
     have h3 : Matrix.trace (R.transpose * R) = d := by rw [hR]; simp
     simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_smul,
       Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
       smul_eq_mul, h1, h2, h3]
     ring
   set co := ((d : ℝ) - 1 / 2) / d; have hco : 0 < co := div_pos (by linarith) hdp
   have hcm : co • (1 : Matrix (Fin d) (Fin d) ℝ) ∈ ConformalMatrices 1 1 :=
     ⟨by rw [det_smul, Fintype.card_fin, det_one, mul_one]; exact pow_pos hco d,
      co, hco, by simp [smul_smul, sq]⟩
   have hub : distToCO 1 1 A ≤ sqrt (((d : ℝ) - 1) / (4 * d)) :=
     (csInf_le (s := homDist 1 1 A '' ConformalMatrices 1 1)
       ⟨0, by rintro _ ⟨_, _, rfl⟩; exact sqrt_nonneg _⟩ ⟨co • 1, hcm, rfl⟩).trans (by
       rw [← sqrt_sq (show 0 ≤ homDist 1 1 A (co • 1) from sqrt_nonneg _)]
       refine sqrt_le_sqrt (le_of_eq ?_)
       rw [hexp co 1 (by simp), Matrix.mul_one, Matrix.diagonal_transpose, Matrix.trace_diagonal,
         hsum_i0]; dsimp [co]; have := hdp.ne'; field_simp; ring)
   have hlb : sqrt (((d : ℝ) - 1) / (4 * d)) ≤ distToCO 1 1 A := by
     refine le_csInf ⟨_, ⟨co • 1, hcm, rfl⟩⟩ ?_
     rintro _ ⟨L, ⟨-, c, hc, hLL⟩, rfl⟩
     let R := c⁻¹ • L
     have hRR : R.transpose * R = 1 := by
       rw [Matrix.mul_one] at hLL
       rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hLL, smul_smul, smul_smul,
         show c⁻¹ * c⁻¹ * c ^ 2 = (c⁻¹ * c) ^ 2 by ring, inv_mul_cancel₀ hc.ne', one_pow,
         one_smul]
     rw [show L = c • R by simp [R, smul_smul, mul_inv_cancel₀ hc.ne'],
       ← sqrt_sq (show 0 ≤ homDist 1 1 A (c • R) from sqrt_nonneg _)]
     refine sqrt_le_sqrt ?_; rw [hexp c R hRR]
     have hrd : ∀ i, R i i ≤ 1 := fun i => by
       have h := congrFun (congrFun hRR i) i
       simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← sq] at h
       nlinarith [show R i i ^ 2 ≤ 1 from h ▸ single_le_sum (fun k _ => sq_nonneg (R k i))
         (mem_univ i)]
     have htr : Matrix.trace (A.transpose * R) ≤ (d : ℝ) - 1 / 2 := by
       have h1 : Matrix.trace (A.transpose * R) ≤ ∑ i : Fin d, if i = i0 then 1 / 2 else 1 := by
         simp only [Matrix.trace, A, Matrix.diagonal_transpose, Matrix.diagonal_mul,
           Matrix.diag_apply]
         exact sum_le_sum fun i _ => by
           by_cases hi : i = i0 <;> simp [hi] <;> linarith [hrd i, hrd i0]
       linarith [h1, hsum_i0 (1 / 2)]
     have hdf : (d : ℝ) - 3 / 4 - 2 * c * (d - 1 / 2) + d * c ^ 2 - (d - 1) / (4 * d) =
         d * (c - co) ^ 2 := by dsimp [co]; have := hdp.ne'; field_simp; ring
     nlinarith [mul_nonneg hdp.le (sq_nonneg (c - co)),
       s4b_ml htr (show 0 ≤ 2 * c by positivity)]
   rw [le_antisymm hub hlb, show ((d : ℝ) - 1) / (4 * d) = ((d - 1) / d) / 4 by ring,
     sqrt_div (div_nonneg (by linarith) hdp.le), show (4 : ℝ) = 2 ^ 2 by norm_num,
     sqrt_sq zero_le_two]
 refine ⟨hδ, hρ, fun p hp => (s4b_ip hd2 (hdp.trans hp) gM rfl).2 hp ?_⟩
 rw [hδ]; exact half_pos (sqrt_pos.mpr (div_pos (by linarith) hdp))
end

/-- Intrinsic Riemannian volume-density ratio `ρ_S = 2^{-d} √(det gM_S(0))` at `southPole d` for an
oriented Riemannian structure `gM` on `UnitSphere d` with `HasStereographicAtlas d gM`. -/
noncomputable def southVolumeRatio {d : ℕ}
    (gM : OrientedRiemannianStructure d (UnitSphere d)) : ℝ :=
  @dite _ (∃ e ∈ gM.charts, e.source = { x | x.1 0 ≠ 1 }) (Classical.propDecidable _)
    (fun h => (2 : ℝ) ^ (-(d : ℝ)) * Real.sqrt ((gM.metric (Classical.choose h)
      (fun i => @ite ℝ (i.1 = 0) (Classical.propDecidable _) 1 0)).det))
    (fun _ => 0)
private lemma s4b_pub_svol {d : ℕ} {gM : OrientedRiemannianStructure d (UnitSphere d)}
   (ha : s3_hasStereo d gM) : southVolumeRatio gM = s4b_sVol gM := by
 have hex : ∃ e ∈ gM.charts, e.source = { x | x.1 0 ≠ 1 } :=
   ⟨stereoSouthChart d, by rw [ha]; exact Or.inl rfl, rfl⟩
 unfold southVolumeRatio s4b_sVol; rw [dif_pos hex]
 obtain ⟨hm, hs⟩ := Classical.choose_spec hex
 have hm' : Classical.choose hex ∈ ({stereoSouthChart d, stereoNorthChart d} : Set _) := ha ▸ hm
 rcases hm' with heq | heq
 · rw [heq]
 · exfalso; have : northPole d ∈ ({ x : UnitSphere d | x.1 0 ≠ 1 } : Set _) := by
     rw [← hs, heq]; exact show (northPole d).1 0 ≠ -1 by simp [northPole]; norm_num
   exact this (by simp [northPole])
/-- Exact total Riemannian volume `Vol(S^d, g_∘) = 2 π^{(d+1)/2} / Γ((d+1)/2)` and unit south-pole
volume ratio `southVolumeRatio g_∘ = 1` of the closed round sphere (`d ≥ 2`). -/
theorem roundSphere_volume {d : ℕ} (hd : 2 ≤ d)
    (g₀ : OrientedRiemannianStructure d (UnitSphere d)) (hg₀ : IsRoundSphere d g₀) :
    g₀.vol.real Set.univ =
      2 * Real.pi ^ (((d : ℝ) + 1) / 2) / Real.Gamma (((d : ℝ) + 1) / 2) ∧
    southVolumeRatio g₀ = 1 := by
  rw [(s3_pub_round_iff hd).mp hg₀, s4b_pub_svol (rfl : s3_hasStereo d (roundSphere d hd))]
  exact s4b_rp hd

/-- Supercritical and conformal-dimension (`p > d/2`, including `p = d`) stereographic Beta
asymptotic of untwisted Mobius dilations: `λ^{d - p} E_p(ψ_λ) → (2^d π^{d/2} Γ(p - d/2) / Γ(p))
δ_S^p ρ_S`, specializing at `p = d` to `δ_S^d ρ_S Vol(S^d, g_∘)`. -/
theorem untwisted_mobius_superhalf_limit {d : ℕ} (hd : 2 ≤ d)
    (gM g₀ : OrientedRiemannianStructure d (UnitSphere d))
    (hatlas : HasStereographicAtlas d gM) (hg₀ : IsRoundSphere d g₀) :
    let δS := pointwiseDistortion gM g₀ id (southPole d)
    let ρS := southVolumeRatio gM
    (∀ p : ℝ, (d : ℝ) / 2 < p →
      Filter.Tendsto
        (fun lam : ℝ => lam ^ ((d : ℝ) - p) * conformalEnergy gM g₀ p (mobiusDilation d lam))
        Filter.atTop
        (nhds (((2 : ℝ) ^ (d : ℝ) * Real.pi ^ ((d : ℝ) / 2) *
          Real.Gamma (p - (d : ℝ) / 2) / Real.Gamma p) * δS ^ p * ρS))) ∧
    Filter.Tendsto
      (fun lam : ℝ => conformalEnergy gM g₀ (d : ℝ) (mobiusDilation d lam))
      Filter.atTop (nhds (δS ^ (d : ℝ) * ρS * g₀.vol.real Set.univ)) := by
  have ha := s3_pub_atlas_iff.mp hatlas
  rw [(s3_pub_round_iff hd).mp hg₀]; dsimp only []; rw [s4b_pub_svol ha]
  exact s4b_sp hd gM ha

/-- Critical half-dimensional (`p = d/2`) logarithmic asymptotic of untwisted Mobius dilations:
`(λ^{d/2} / log λ) E_{d/2}(ψ_λ) → (2^{d+1} π^{d/2} / Γ(d/2)) δ_S^{d/2} ρ_S`. -/
theorem untwisted_mobius_critical_half_limit {d : ℕ} (hd : 2 ≤ d)
    (gM g₀ : OrientedRiemannianStructure d (UnitSphere d))
    (hatlas : HasStereographicAtlas d gM) (hg₀ : IsRoundSphere d g₀) :
    let δS := pointwiseDistortion gM g₀ id (southPole d)
    let ρS := southVolumeRatio gM
    Filter.Tendsto
      (fun lam : ℝ => (lam ^ ((d : ℝ) / 2) / Real.log lam) *
        conformalEnergy gM g₀ ((d : ℝ) / 2) (mobiusDilation d lam))
      Filter.atTop
      (nhds (((2 : ℝ) ^ ((d : ℝ) + 1) * Real.pi ^ ((d : ℝ) / 2) /
        Real.Gamma ((d : ℝ) / 2)) * δS ^ ((d : ℝ) / 2) * ρS)) := by
  have ha := s3_pub_atlas_iff.mp hatlas
  rw [(s3_pub_round_iff hd).mp hg₀]; dsimp only []; rw [s4b_pub_svol ha]
  exact s4b_cp hd gM ha

/-- Sub-half-dimensional (`0 < p < d/2`) global singular-integral limit of untwisted Mobius
dilations: `λ^p E_p(ψ_λ) → ∫ (2 / (1 + x_0))^p dist^p(d(id)_x, CO(gM_x, (g_∘)_x)) dVol_{gM}`. -/
theorem untwisted_mobius_subhalf_limit {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp0 : 0 < p) (hp : p < (d : ℝ) / 2)
    (gM g₀ : OrientedRiemannianStructure d (UnitSphere d))
    (hatlas : HasStereographicAtlas d gM) (hg₀ : IsRoundSphere d g₀) :
    Filter.Tendsto
      (fun lam : ℝ => lam ^ p * conformalEnergy gM g₀ p (mobiusDilation d lam))
      Filter.atTop
      (nhds (∫ x : UnitSphere d,
        (2 / (1 + x.1 0)) ^ p * pointwiseDistortion gM g₀ id x ^ p ∂gM.vol)) := by
  rw [(s3_pub_round_iff hd).mp hg₀]; exact s4b_bp hd hp0 hp gM (s3_pub_atlas_iff.mp hatlas)

/-- Necessary and sufficient characterization of energy collapse along untwisted Mobius dilations
(`d ≥ 2`, `p > 0`): `E_p(ψ_λ) → 0` as `λ → ∞` iff `p < d` or `δ_S = 0`, whereas `E_p(ψ_λ) → +∞`
whenever `p > d` and `δ_S > 0`. -/
theorem untwisted_mobius_tendsto_zero_iff {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p)
    (gM g₀ : OrientedRiemannianStructure d (UnitSphere d))
    (hatlas : HasStereographicAtlas d gM) (hg₀ : IsRoundSphere d g₀) :
    let δS := pointwiseDistortion gM g₀ id (southPole d)
    (Filter.Tendsto (fun lam : ℝ => conformalEnergy gM g₀ p (mobiusDilation d lam))
        Filter.atTop (nhds 0) ↔ p < (d : ℝ) ∨ δS = 0) ∧
    ((d : ℝ) < p → 0 < δS →
      Filter.Tendsto (fun lam : ℝ => conformalEnergy gM g₀ p (mobiusDilation d lam))
        Filter.atTop Filter.atTop) := by
  rw [(s3_pub_round_iff hd).mp hg₀]; exact s4b_ip hd hp gM (s3_pub_atlas_iff.mp hatlas)

/-- Closed-form south-pole invariants `δ_S = √((d - 1)/d) / 2 > 0` and `ρ_S = 2` for every deformed
sphere `IsDeformedSphere d gM` (`d ≥ 3`), certifying supercritical blow-up `E_p(ψ_λ) → +∞` for all
`p > d` along untwisted Mobius dilations. -/
theorem deformedSphere_southPole_invariants_and_divergence {d : ℕ} (hd : 3 ≤ d)
    (gM g₀ : OrientedRiemannianStructure d (UnitSphere d))
    (hgM : IsDeformedSphere d gM) (hg₀ : IsRoundSphere d g₀) :
    pointwiseDistortion gM g₀ id (southPole d) = Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) / 2 ∧
    southVolumeRatio gM = 2 ∧
    ∀ p : ℝ, (d : ℝ) < p →
      Filter.Tendsto (fun lam : ℝ => conformalEnergy gM g₀ p (mobiusDilation d lam))
        Filter.atTop Filter.atTop := by
  have hd2 : 2 ≤ d := Nat.le_of_succ_le hd; have hd1 : 1 ≤ d := by omega
  obtain ⟨_, hat, hS, _⟩ := hgM; have ha := s3_pub_atlas_iff.mp hat
  rw [(s3_pub_round_iff hd2).mp hg₀, s4b_pub_svol ha]
  have hm0 : gM.metric (stereoSouthChart d) (expShift 0) =
      (deformedSphere d hd).metric (stereoSouthChart d) (expShift 0) := by
    have h1 := hS (stereoSouthChart d) (by rw [ha]; exact Or.inl rfl) rfl 0 (by simp)
    have h2 := (s3_pub_deformed hd).2.2.1 (stereoSouthChart d) (Or.inl rfl) rfl 0 (by simp)
    exact h1.trans h2.symm
  obtain ⟨hδ, hρ, _⟩ := s4b_dp hd
  have hδ' : pointwiseDistortion gM (roundSphere d hd2) id (southPole d) =
      Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) / 2 := by
    rw [← hδ, ← (mobiusDilation_charts (d := d) zero_lt_one).2.2.1, ← southPt_zero,
      (mobiusDilation_diffeo_any hd1 (gM := gM) ha
        (rfl : s3_hasStereo d (roundSphere d hd2)) zero_lt_one).2 0,
      (mobiusDilation_diffeo_any hd1 (gM := deformedSphere d hd)
        (rfl : s3_hasStereo d (deformedSphere d hd))
        (rfl : s3_hasStereo d (roundSphere d hd2)) zero_lt_one).2 0, hm0]
  have hρ' : s4b_sVol gM = 2 := by
    rw [← hρ]; unfold s4b_sVol; rw [← s4b_exp0, hm0]
  refine ⟨hδ', hρ', fun p hp => (s4b_ip hd2 (lt_trans (Nat.cast_pos.mpr (by omega)) hp)
    gM ha).2 hp ?_⟩
  rw [hδ']; exact half_pos (Real.sqrt_pos.mpr (div_pos
    (by linarith [show (3 : ℝ) ≤ d from Nat.cast_le.mpr hd]) (Nat.cast_pos.mpr (by omega))))

/-- Complete all-dimension, all-exponent closed-manifold failure of conformal `L^p` rigidity: for
every dimension `d ≥ 2` and every exponent `p > 0` (including the entire supercritical regime
`p > d`), there exist closed (compact, boundaryless) connected oriented smooth `d`-dimensional
Riemannian manifolds `(M, gM)` and `(N, gN)` such that the space of smooth orientation-preserving
immersions `M → N` is nonempty, `inf_{f ∈ F} E_p(f) = 0`, yet no smooth conformal immersion
`f : M → N` (of either orientation) exists. -/
theorem mathoverflow_292695_closed_all_dim (d : ℕ) (p : ℝ) (hd : 2 ≤ d) (hp : 0 < p) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : CompactSpace M) (_ : ConnectedSpace M) (_ : MeasurableSpace M) (_ : BorelSpace M)
      (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SecondCountableTopology N)
      (_ : CompactSpace N) (_ : ConnectedSpace N) (_ : MeasurableSpace N) (_ : BorelSpace N)
      (gM : OrientedRiemannianStructure d M) (gN : OrientedRiemannianStructure d N),
      IsClosedManifold gM ∧ IsClosedManifold gN ∧
      (∃ f : M → N, IsOrientationPreservingImmersion gM gN f) ∧
      (⨅ f : { f : M → N // IsSmoothImmersion gM gN f },
        conformalEnergy gM gN p f.1) = 0 ∧
      ¬ ∃ f : M → N, IsSmoothConformalImmersion gM gN f := by
  by_cases h2 : d = 2
  · subst h2; obtain ⟨-, hk, -, hinf, hno⟩ := s5_pell_p hp
    exact ⟨FlatTorus, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, FlatTorus, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance,
      flatTorusRiemannian 1 zero_lt_one,
      flatTorusRiemannian (Real.sqrt 2) (Real.sqrt_pos.mpr zero_lt_two),
      isClosedManifold_flatTorus zero_lt_one,
      isClosedManifold_flatTorus (Real.sqrt_pos.mpr zero_lt_two),
      ⟨pellCovering 1, (hk 1 le_rfl).1⟩, hinf, hno⟩
  · have hd3 : 3 ≤ d := by omega
    have : NeZero d := ⟨by omega⟩
    obtain ⟨⟨gM, gN, hgM, hgN⟩, hsp⟩ := closed_sphere_diffeo_disproof_all_dim hd3 hp
    obtain ⟨hcM, -, hcN, ⟨f, hf⟩, -, hinf, hno⟩ := hsp gM gN hgM hgN
    exact ⟨UnitSphere d, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, UnitSphere d, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance,
      gM, gN,
      hcM, hcN, ⟨f, hf.choose_spec.2.2.1⟩, hinf, hno⟩

/-- Main disproof of MathOverflow 292695 (Asaf Shachar, 2018): supercritical conformal `L^p`
rigidity (`p > d`) fails for compact connected oriented `d`-dimensional Riemannian manifolds, even
when both `M` and `N` are closed connected oriented manifolds (`S^d` for every `d ≥ 3` via twisted
Mobius whitening diffeomorphisms, and `T^2` for `d = 2` via Pell covering immersions). -/
theorem mathoverflow_292695_disproof :
    ¬ (∀ (d : ℕ) (p : ℝ), 2 ≤ d → (d : ℝ) < p →
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
        (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
        [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N] [BorelSpace N]
        (gM : OrientedRiemannianStructure d M) (gN : OrientedRiemannianStructure d N),
        (∃ f : M → N, IsSmoothImmersion gM gN f) →
        (⨅ f : { f : M → N // IsSmoothImmersion gM gN f },
          conformalEnergy gM gN p f.1) = 0 →
        ∃ f : M → N, IsSmoothConformalImmersion gM gN f) := by
  intro hall
  obtain ⟨⟨gM, gN, hgM, hgN⟩, hsp⟩ :=
    closed_sphere_diffeo_disproof_all_dim (d := 3) le_rfl (p := 4) (by norm_num)
  obtain ⟨-, -, -, ⟨f₀, hf₀⟩, -, hinf, hno⟩ := hsp gM gN hgM hgN
  exact hno (hall 3 4 (by norm_num) (by norm_num) (UnitSphere 3) (UnitSphere 3) gM gN
    ⟨f₀, hf₀.choose_spec.2.2.1.1⟩ hinf)

end Mathoverflow292695

end
