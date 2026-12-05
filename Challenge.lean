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

def HalfSpace (d : ℕ) : Set (Fin d → ℝ) :=
  { x | ∀ i : Fin d, i.1 = 0 → 0 ≤ x i }

def ConformalMatrices {d : ℕ} (G H : Matrix (Fin d) (Fin d) ℝ) :
    Set (Matrix (Fin d) (Fin d) ℝ) :=
  { L | 0 < L.det ∧ ∃ c : ℝ, 0 < c ∧ L.transpose * H * L = (c ^ 2) • G }

noncomputable def homDist {d : ℕ} (G H A B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Real.sqrt (Matrix.trace (G⁻¹ * (A - B).transpose * H * (A - B)))

noncomputable def distToCO {d : ℕ} (G H A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sInf (homDist G H A '' ConformalMatrices G H)

noncomputable def chartRep {d : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (e₁ : OpenPartialHomeomorph M (HalfSpace d)) (e₂ : OpenPartialHomeomorph N (HalfSpace d))
    (f : M → N) (u : Fin d → ℝ) : Fin d → ℝ :=
  @dite _ (u ∈ HalfSpace d) (Classical.propDecidable _)
    (fun hu => (e₂ (f (e₁.symm ⟨u, hu⟩))).1) (fun _ => 0)

noncomputable def localJacobian {d : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (e₁ : OpenPartialHomeomorph M (HalfSpace d)) (e₂ : OpenPartialHomeomorph N (HalfSpace d))
    (f : M → N) (x : M) : Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix' (fderivWithin ℝ (chartRep e₁ e₂ f) (HalfSpace d) (e₁ x).1).toLinearMap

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

def IsSmoothImmersion {d : ℕ} {M N : Type} [TopologicalSpace M] [MeasurableSpace M]
    [TopologicalSpace N] [MeasurableSpace N]
    (gM : OrientedRiemannianStructure d M) (gN : OrientedRiemannianStructure d N)
    (f : M → N) : Prop :=
  Continuous f ∧ ∀ x : M, ∀ e₁ ∈ gM.charts, x ∈ e₁.source →
    ∀ e₂ ∈ gN.charts, f x ∈ e₂.source →
      ContDiffWithinAt ℝ (⊤ : ℕ∞) (chartRep e₁ e₂ f) (HalfSpace d) (e₁ x).1 ∧
        Function.Injective (fderivWithin ℝ (chartRep e₁ e₂ f) (HalfSpace d) (e₁ x).1)

def IsSmoothConformalImmersion {d : ℕ} {M N : Type} [TopologicalSpace M] [MeasurableSpace M]
    [TopologicalSpace N] [MeasurableSpace N]
    (gM : OrientedRiemannianStructure d M) (gN : OrientedRiemannianStructure d N)
    (f : M → N) : Prop :=
  IsSmoothImmersion gM gN f ∧ ∀ x : M, ∀ e₁ ∈ gM.charts, x ∈ e₁.source →
    ∀ e₂ ∈ gN.charts, f x ∈ e₂.source → ∃ c : ℝ, 0 < c ∧
      (localJacobian e₁ e₂ f x).transpose * gN.metric e₂ (e₂ (f x)).1 * localJacobian e₁ e₂ f x =
        (c ^ 2) • gM.metric e₁ (e₁ x).1

noncomputable def pointwiseDistortion {d : ℕ} {M N : Type}
    [TopologicalSpace M] [MeasurableSpace M] [TopologicalSpace N] [MeasurableSpace N]
    (gM : OrientedRiemannianStructure d M) (gN : OrientedRiemannianStructure d N)
    (f : M → N) (x : M) : ℝ :=
  let e₁ := Classical.choose (gM.cover x)
  let e₂ := Classical.choose (gN.cover (f x))
  distToCO (gM.metric e₁ (e₁ x).1) (gN.metric e₂ (e₂ (f x)).1) (localJacobian e₁ e₂ f x)

noncomputable def conformalEnergy {d : ℕ} {M N : Type}
    [TopologicalSpace M] [MeasurableSpace M] [TopologicalSpace N] [MeasurableSpace N]
    (gM : OrientedRiemannianStructure d M) (gN : OrientedRiemannianStructure d N)
    (p : ℝ) (f : M → N) : ℝ :=
  ∫ x : M, pointwiseDistortion gM gN f x ^ p ∂gM.vol

def IsClosedManifold {d : ℕ} {M : Type} [TopologicalSpace M] [MeasurableSpace M]
    (gM : OrientedRiemannianStructure d M) : Prop :=
  ∀ e ∈ gM.charts, ∀ x ∈ e.source, ∀ i : Fin d, i.1 = 0 → 0 < (e x).1 i

def IsOrientationPreservingImmersion {d : ℕ} {M N : Type}
    [TopologicalSpace M] [MeasurableSpace M] [TopologicalSpace N] [MeasurableSpace N]
    (gM : OrientedRiemannianStructure d M) (gN : OrientedRiemannianStructure d N)
    (f : M → N) : Prop :=
  IsSmoothImmersion gM gN f ∧ ∀ x : M, ∀ e₁ ∈ gM.charts, x ∈ e₁.source →
    ∀ e₂ ∈ gN.charts, f x ∈ e₂.source → 0 < (localJacobian e₁ e₂ f x).det

def IsSmoothOrientedDiffeo {d : ℕ} {M N : Type}
    [TopologicalSpace M] [MeasurableSpace M] [TopologicalSpace N] [MeasurableSpace N]
    (gM : OrientedRiemannianStructure d M) (gN : OrientedRiemannianStructure d N)
    (f : M → N) : Prop :=
  ∃ fInv : N → M, Function.LeftInverse fInv f ∧ Function.RightInverse fInv f ∧
    IsOrientationPreservingImmersion gM gN f ∧ IsOrientationPreservingImmersion gN gM fInv

noncomputable def singularValues {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) : ℝ :=
  Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvalues₀
    (Fin.cast (Fintype.card_fin d).symm i))

noncomputable def signedSingularTrace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d,
    (@ite ℝ (i.1 + 1 = d ∧ A.det < 0) (Classical.propDecidable _) (-1) 1) * singularValues A i

theorem distToCO_chart_invariant {d : ℕ} {G H J₁ J₂ : Matrix (Fin d) (Fin d) ℝ}
    (hJ₁ : 0 < J₁.det) (hJ₂ : 0 < J₂.det) (A : Matrix (Fin d) (Fin d) ℝ) :
    distToCO (J₁.transpose * G * J₁) (J₂.transpose * H * J₂) (J₂⁻¹ * A * J₁) =
      distToCO G H A := by
  sorry

theorem distToCO_basic_properties {d : ℕ} (hd : 1 ≤ d) {G H : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.PosDef) (hH : H.PosDef) (A B : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ distToCO G H A ∧
      distToCO G H A ≤ homDist G H A 0 ∧
      |distToCO G H A - distToCO G H B| ≤ homDist G H A B ∧
      (∀ c : ℝ, 0 < c → distToCO G H (c • A) = c * distToCO G H A) ∧
      (∀ a b : ℝ, 0 < a → 0 < b →
        distToCO ((a ^ 2) • G) ((b ^ 2) • H) A = (b / a) * distToCO G H A) ∧
      (distToCO G H A = 0 ↔ A = 0 ∨ A ∈ ConformalMatrices G H) := by
  sorry

theorem distToCO_euclidean_sq_eq_signed_svd {d : ℕ} (hd : 2 ≤ d)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ signedSingularTrace A ∧
      distToCO 1 1 A ^ 2 =
        (∑ i : Fin d, ∑ j : Fin d, A i j ^ 2) - signedSingularTrace A ^ 2 / (d : ℝ) ∧
      (∑ i : Fin d, ∑ j : Fin d, A i j ^ 2) = ∑ i : Fin d, singularValues A i ^ 2 := by
  sorry

theorem distToCO_fin_two_sq_and_convex (A : Matrix (Fin 2) (Fin 2) ℝ) :
    distToCO 1 1 A = Real.sqrt (((A 0 0 - A 1 1) ^ 2 + (A 0 1 + A 1 0) ^ 2) / 2) ∧
      distToCO 1 1 A ^ 2 = ((A 0 0 - A 1 1) ^ 2 + (A 0 1 + A 1 0) ^ 2) / 2 ∧
      distToCO 1 1 A ^ 2 = ((∑ i : Fin 2, ∑ j : Fin 2, A i j ^ 2) - 2 * A.det) / 2 ∧
      ∀ p : ℝ, 1 ≤ p →
        ConvexOn ℝ Set.univ (fun B : Matrix (Fin 2) (Fin 2) ℝ => distToCO 1 1 B ^ p) := by
  sorry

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
  sorry

noncomputable def coordDeriv {d : ℕ} (m : Fin d) (φ : (Fin d → ℝ) → ℝ) (u : Fin d → ℝ) : ℝ :=
  fderiv ℝ φ u (Pi.single m 1)

noncomputable def christoffelFirst {d : ℕ} (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → ℝ) (p a b : Fin d) : ℝ :=
  (coordDeriv a (fun w => g w b p) u + coordDeriv b (fun w => g w a p) u -
    coordDeriv p (fun w => g w a b) u) / 2

noncomputable def christoffelSecond {d : ℕ} (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → ℝ) (m a b : Fin d) : ℝ :=
  ∑ p : Fin d, (g u)⁻¹ m p * christoffelFirst g u p a b

noncomputable def riemannCovariant {d : ℕ} (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → ℝ) (i j k l : Fin d) : ℝ :=
  (coordDeriv j (coordDeriv k (fun w => g w i l)) u +
    coordDeriv i (coordDeriv l (fun w => g w j k)) u -
    coordDeriv i (coordDeriv k (fun w => g w j l)) u -
    coordDeriv j (coordDeriv l (fun w => g w i k)) u) / 2 +
  ∑ p : Fin d, ∑ q : Fin d, (g u)⁻¹ p q *
    (christoffelFirst g u p j k * christoffelFirst g u q i l -
      christoffelFirst g u p i k * christoffelFirst g u q j l)

noncomputable def ricciTensor {d : ℕ} (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → ℝ) (i k : Fin d) : ℝ :=
  ∑ j : Fin d, ∑ l : Fin d, (g u)⁻¹ j l * riemannCovariant g u i j k l

noncomputable def scalarCurvature {d : ℕ} (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ k : Fin d, (g u)⁻¹ i k * ricciTensor g u i k

noncomputable def schoutenTensor {d : ℕ} (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → ℝ) (i k : Fin d) : ℝ :=
  (ricciTensor g u i k - scalarCurvature g u / (2 * ((d : ℝ) - 1)) * g u i k) / ((d : ℝ) - 2)

noncomputable def weylTensor {d : ℕ} (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → ℝ) (i j k l : Fin d) : ℝ :=
  riemannCovariant g u i j k l -
    (schoutenTensor g u i k * g u j l + schoutenTensor g u j l * g u i k -
      schoutenTensor g u i l * g u j k - schoutenTensor g u j k * g u i l)

noncomputable def cottonTensor {d : ℕ} (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → ℝ) (i j k : Fin d) : ℝ :=
  (coordDeriv k (fun w => schoutenTensor g w i j) u -
    ∑ m : Fin d, (christoffelSecond g u m k i * schoutenTensor g u m j +
      christoffelSecond g u m k j * schoutenTensor g u i m)) -
  (coordDeriv j (fun w => schoutenTensor g w i k) u -
    ∑ m : Fin d, (christoffelSecond g u m j i * schoutenTensor g u m k +
      christoffelSecond g u m j k * schoutenTensor g u i m))

noncomputable def radialCutoff (s : ℝ) : ℝ :=
  Real.smoothTransition (2 * (3 / 4 - s))

noncomputable def weylObstructionMetric (d : ℕ) (u : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i =>
    1 + (@ite ℝ (i.1 = 0) (Classical.propDecidable _)
      ((1 / 2 : ℝ) * radialCutoff (∑ k : Fin d, u k ^ 2) *
        (∑ k : Fin d, @ite ℝ (k.1 = 2) (Classical.propDecidable _) (u k) 0) ^ 2) 0)

noncomputable def cottonObstructionMetric (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun i =>
    1 + (@ite ℝ (i = 0) (Classical.propDecidable _)
      ((1 / 6 : ℝ) * radialCutoff (∑ k : Fin 3, u k ^ 2) * u 1 * u 2 ^ 2) 0)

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
  sorry

theorem not_localConformalImmersion_weylObstruction {d : ℕ} (hd : 4 ≤ d)
    (Φ : (Fin d → ℝ) → (Fin d → ℝ))
    (hΦ : ContDiffAt ℝ (3 : WithTop ℕ∞) Φ 0)
    (hconf : ∀ᶠ u in nhds (0 : Fin d → ℝ), ∃ c : ℝ, 0 < c ∧
      (LinearMap.toMatrix' (fderiv ℝ Φ u).toLinearMap).transpose *
        LinearMap.toMatrix' (fderiv ℝ Φ u).toLinearMap =
        (c ^ 2) • weylObstructionMetric d u) : False := by
  sorry

theorem cottonTensor_cottonObstructionMetric_zero :
    cottonTensor cottonObstructionMetric 0 0 0 1 = -(1 / 12) ∧
      cottonTensor cottonObstructionMetric 0 0 1 0 = 1 / 12 ∧
      cottonTensor cottonObstructionMetric 0 2 1 2 = -(1 / 12) ∧
      cottonTensor cottonObstructionMetric 0 2 2 1 = 1 / 12 ∧
      cottonTensor cottonObstructionMetric 0 0 0 1 ≠ 0 ∧
      (∀ u : Fin 3 → ℝ, (cottonObstructionMetric u).PosDef) ∧
      (∀ a b : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun u => cottonObstructionMetric u a b)) ∧
      (∀ u : Fin 3 → ℝ, 3 / 4 ≤ ∑ k : Fin 3, u k ^ 2 → cottonObstructionMetric u = 1) := by
  sorry

theorem not_localConformalImmersion_cottonObstruction
    (Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hΦ : ContDiffAt ℝ (4 : WithTop ℕ∞) Φ 0)
    (hconf : ∀ᶠ u in nhds (0 : Fin 3 → ℝ), ∃ c : ℝ, 0 < c ∧
      (LinearMap.toMatrix' (fderiv ℝ Φ u).toLinearMap).transpose *
        LinearMap.toMatrix' (fderiv ℝ Φ u).toLinearMap =
        (c ^ 2) • cottonObstructionMetric u) : False := by
  sorry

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
  sorry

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

noncomputable def southPole (d : ℕ) : UnitSphere d :=
  ⟨fun i => @ite ℝ (i = 0) (Classical.propDecidable _) (-1) 0,
   (Finset.sum_eq_single (0 : Fin (d + 1))
     (fun _ _ hj => (congrArg (· ^ 2) (if_neg hj)).trans (zero_pow (Nat.succ_ne_zero 1)))
     (fun h => (h (Finset.mem_univ 0)).elim)).trans
     ((congrArg (· ^ 2) (if_pos rfl)).trans neg_one_sq)⟩

noncomputable def northPole (d : ℕ) : UnitSphere d :=
  ⟨fun i => @ite ℝ (i = 0) (Classical.propDecidable _) 1 0,
   (Finset.sum_eq_single (0 : Fin (d + 1))
     (fun _ _ hj => (congrArg (· ^ 2) (if_neg hj)).trans (zero_pow (Nat.succ_ne_zero 1)))
     (fun h => (h (Finset.mem_univ 0)).elim)).trans
     ((congrArg (· ^ 2) (if_pos rfl)).trans (one_pow 2))⟩

noncomputable def mobiusDilation (d : ℕ) (lam : ℝ) (x : UnitSphere d) : UnitSphere d :=
  @dite _ (0 < lam ∧ ∃ y : UnitSphere d, y.1 = Fin.cases
      ((lam ^ 2 * (1 + x.1 0) - (1 - x.1 0)) / ((1 - x.1 0) + lam ^ 2 * (1 + x.1 0)))
      (fun j : Fin d => 2 * lam * x.1 j.succ / ((1 - x.1 0) + lam ^ 2 * (1 + x.1 0))))
    (Classical.propDecidable _) (fun h => Classical.choose h.2) (fun _ => x)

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

def IsRoundSphere (d : ℕ) (g₀ : OrientedRiemannianStructure d (UnitSphere d)) : Prop :=
  HasStereographicAtlas d g₀ ∧
    ∀ e : OpenPartialHomeomorph (UnitSphere d) (HalfSpace d), ∀ v : Fin d → ℝ,
      let u : Fin d → ℝ := fun i =>
        @ite ℝ (i.1 = 0) (Classical.propDecidable _) (Real.log (v i)) (v i)
      let J : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun i =>
        if i.1 = 0 then Real.exp (-u i) else 1
      g₀.metric e v = J.transpose * ((4 / (1 + ∑ k, u k ^ 2) ^ 2) • 1) * J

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

theorem mobiusDilation_isSmoothOrientedDiffeo {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam) :
    (∃ g₀ : OrientedRiemannianStructure d (UnitSphere d), IsRoundSphere d g₀) ∧
    ∀ g₀ : OrientedRiemannianStructure d (UnitSphere d), IsRoundSphere d g₀ →
      IsClosedManifold g₀ ∧ HasStereographicAtlas d g₀ ∧
      IsSmoothOrientedDiffeo g₀ g₀ (mobiusDilation d lam) ∧
      IsSmoothConformalImmersion g₀ g₀ (mobiusDilation d lam) ∧
      mobiusDilation d lam (southPole d) = southPole d ∧
      mobiusDilation d lam (northPole d) = northPole d := by
  sorry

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
  sorry

theorem closed_sphere_universal_diffeo_inf_zero {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p)
    (gM g₀ : OrientedRiemannianStructure d (UnitSphere d))
    (hatlas : HasStereographicAtlas d gM) (hg₀ : IsRoundSphere d g₀) :
    (⨅ f : { f : UnitSphere d → UnitSphere d // IsSmoothOrientedDiffeo gM g₀ f },
      conformalEnergy gM g₀ p f.1) = 0 ∧
    (⨅ f : { f : UnitSphere d → UnitSphere d // IsSmoothImmersion gM g₀ f },
      conformalEnergy gM g₀ p f.1) = 0 := by
  sorry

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
  sorry

abbrev FlatTorus : Type := UnitSphere 1 × UnitSphere 1

noncomputable def torusProj (u : Fin 2 → ℝ) : FlatTorus :=
  (⟨![Real.cos (2 * Real.pi * u 0), Real.sin (2 * Real.pi * u 0)],
    (Fin.sum_univ_two _).trans (Real.cos_sq_add_sin_sq (2 * Real.pi * u 0))⟩,
   ⟨![Real.cos (2 * Real.pi * u 1), Real.sin (2 * Real.pi * u 1)],
    (Fin.sum_univ_two _).trans (Real.cos_sq_add_sin_sq (2 * Real.pi * u 1))⟩)

noncomputable def torusLinearMap (f : FlatTorus → FlatTorus) : Matrix (Fin 2) (Fin 2) ℤ :=
  @dite _ (∃ M : Matrix (Fin 2) (Fin 2) ℤ, ∃ F : (Fin 2 → ℝ) → (Fin 2 → ℝ), Continuous F ∧
      (∀ u : Fin 2 → ℝ, torusProj (F u) = f (torusProj u)) ∧
      ∀ (u : Fin 2 → ℝ) (m : Fin 2 → ℤ),
        F (u + fun i => (m i : ℝ)) =
          F u + (M.map (Int.cast : ℤ → ℝ)).mulVec (fun i => (m i : ℝ)))
    (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => 0)

noncomputable def torusDegree (f : FlatTorus → FlatTorus) : ℤ :=
  (torusLinearMap f).det

noncomputable def torusMapOfMatrix (M : Matrix (Fin 2) (Fin 2) ℤ) (x : FlatTorus) : FlatTorus :=
  @dite _ (∃ u : Fin 2 → ℝ, torusProj u = x) (Classical.propDecidable _)
    (fun h => torusProj ((M.map (Int.cast : ℤ → ℝ)).mulVec (Classical.choose h))) (fun _ => x)

def pellPair : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 => ((pellPair k).1 + 2 * (pellPair k).2, (pellPair k).1 + (pellPair k).2)

noncomputable def pellCovering (k : ℕ) : FlatTorus → FlatTorus :=
  torusMapOfMatrix (Matrix.diagonal ![((pellPair k).1 : ℤ), ((pellPair k).2 : ℤ)])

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

theorem flatTorus_conformalImmersion_iff {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    (∃ g₁ : OrientedRiemannianStructure 2 FlatTorus, IsFlatTorus L₁ g₁) ∧
    ∀ g₁ g₂ : OrientedRiemannianStructure 2 FlatTorus, IsFlatTorus L₁ g₁ → IsFlatTorus L₂ g₂ →
      IsClosedManifold g₁ ∧ g₁.vol.real Set.univ = L₁ ∧
      ((∃ f : FlatTorus → FlatTorus, IsSmoothConformalImmersion g₁ g₂ f) ↔
        (∃ q : ℚ, L₂ / L₁ = (q : ℝ)) ∨ (∃ q : ℚ, L₁ * L₂ = (q : ℝ))) := by
  sorry

theorem flatTorus_universal_covering_inf_zero {L₁ L₂ p : ℝ} (hp : 0 < p)
    (g₁ g₂ : OrientedRiemannianStructure 2 FlatTorus)
    (hg₁ : IsFlatTorus L₁ g₁) (hg₂ : IsFlatTorus L₂ g₂) :
    (⨅ f : { f : FlatTorus → FlatTorus // IsOrientationPreservingImmersion g₁ g₂ f },
      conformalEnergy g₁ g₂ p f.1) = 0 ∧
    (⨅ f : { f : FlatTorus → FlatTorus // IsSmoothImmersion g₁ g₂ f },
      conformalEnergy g₁ g₂ p f.1) = 0 := by
  sorry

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
  sorry

theorem flatTorus_diffeo_energy_isLeast {L₁ L₂ p : ℝ} (hp : 1 ≤ p)
    (g₁ g₂ : OrientedRiemannianStructure 2 FlatTorus)
    (hg₁ : IsFlatTorus L₁ g₁) (hg₂ : IsFlatTorus L₂ g₂) :
    let m₀ := L₁ * (min |L₂ - L₁| |1 - L₁ * L₂| / (Real.sqrt 2 * L₁)) ^ p
    IsLeast (conformalEnergy g₁ g₂ p '' { f | IsSmoothOrientedDiffeo g₁ g₂ f }) m₀ ∧
    ((⨅ f : { f : FlatTorus → FlatTorus // IsSmoothOrientedDiffeo g₁ g₂ f },
        conformalEnergy g₁ g₂ p f.1) = 0 ↔ L₂ = L₁ ∨ L₁ * L₂ = 1) := by
  sorry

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
  sorry

noncomputable def southVolumeRatio {d : ℕ}
    (gM : OrientedRiemannianStructure d (UnitSphere d)) : ℝ :=
  @dite _ (∃ e ∈ gM.charts, e.source = { x | x.1 0 ≠ 1 }) (Classical.propDecidable _)
    (fun h => (2 : ℝ) ^ (-(d : ℝ)) * Real.sqrt ((gM.metric (Classical.choose h)
      (fun i => @ite ℝ (i.1 = 0) (Classical.propDecidable _) 1 0)).det))
    (fun _ => 0)

theorem roundSphere_volume {d : ℕ} (hd : 2 ≤ d)
    (g₀ : OrientedRiemannianStructure d (UnitSphere d)) (hg₀ : IsRoundSphere d g₀) :
    g₀.vol.real Set.univ =
      2 * Real.pi ^ (((d : ℝ) + 1) / 2) / Real.Gamma (((d : ℝ) + 1) / 2) ∧
    southVolumeRatio g₀ = 1 := by
  sorry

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
  sorry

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
  sorry

theorem untwisted_mobius_subhalf_limit {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp0 : 0 < p) (hp : p < (d : ℝ) / 2)
    (gM g₀ : OrientedRiemannianStructure d (UnitSphere d))
    (hatlas : HasStereographicAtlas d gM) (hg₀ : IsRoundSphere d g₀) :
    Filter.Tendsto
      (fun lam : ℝ => lam ^ p * conformalEnergy gM g₀ p (mobiusDilation d lam))
      Filter.atTop
      (nhds (∫ x : UnitSphere d,
        (2 / (1 + x.1 0)) ^ p * pointwiseDistortion gM g₀ id x ^ p ∂gM.vol)) := by
  sorry

theorem untwisted_mobius_tendsto_zero_iff {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p)
    (gM g₀ : OrientedRiemannianStructure d (UnitSphere d))
    (hatlas : HasStereographicAtlas d gM) (hg₀ : IsRoundSphere d g₀) :
    let δS := pointwiseDistortion gM g₀ id (southPole d)
    (Filter.Tendsto (fun lam : ℝ => conformalEnergy gM g₀ p (mobiusDilation d lam))
        Filter.atTop (nhds 0) ↔ p < (d : ℝ) ∨ δS = 0) ∧
    ((d : ℝ) < p → 0 < δS →
      Filter.Tendsto (fun lam : ℝ => conformalEnergy gM g₀ p (mobiusDilation d lam))
        Filter.atTop Filter.atTop) := by
  sorry

theorem deformedSphere_southPole_invariants_and_divergence {d : ℕ} (hd : 3 ≤ d)
    (gM g₀ : OrientedRiemannianStructure d (UnitSphere d))
    (hgM : IsDeformedSphere d gM) (hg₀ : IsRoundSphere d g₀) :
    pointwiseDistortion gM g₀ id (southPole d) = Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) / 2 ∧
    southVolumeRatio gM = 2 ∧
    ∀ p : ℝ, (d : ℝ) < p →
      Filter.Tendsto (fun lam : ℝ => conformalEnergy gM g₀ p (mobiusDilation d lam))
        Filter.atTop Filter.atTop := by
  sorry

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
  sorry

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
  sorry

end Mathoverflow292695

end
