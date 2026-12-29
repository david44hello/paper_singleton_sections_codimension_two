-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.Chart

/-!
# From almost every matrix to almost every plane

Almost every `k`-plane is the graph of a matrix, and the invariant measure has the null sets of Lebesgue measure on matrices.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k m : ℕ}

/-- `ℝᵏ × ℝᵐ` and `ℝ^{k+m}` have the same coordinates. -/
noncomputable def glue (k m : ℕ) : Z k m ≃L[ℝ] E (k + m) where
  toFun z := WithLp.toLp 2 (Fin.append (fun i ↦ z.1 i) (fun i ↦ z.2 i))
  invFun x := (WithLp.toLp 2 fun i ↦ x (Fin.castAdd m i), WithLp.toLp 2 fun i ↦ x (Fin.natAdd k i))
  map_add' x y := by
    ext i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
  map_smul' c x := by
    ext i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
  left_inv z := by ext i <;> simp
  right_inv x := by
    ext i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [Fin.append_left]; fun_prop
    · simp only [Fin.append_right]; fun_prop
  continuous_invFun := by fun_prop

/-! ### Matrices with `k` columns, their upper block and their graph matrix -/

/-- The upper `k × k` block. -/
private def upB (G : Matrix (Fin (k + m)) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ G (Fin.castAdd m i) j

/-- The lower `m × k` block. -/
private def loB (G : Matrix (Fin (k + m)) (Fin k) ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun i j ↦ G (Fin.natAdd k i) j

/-- The first `k` columns of a square matrix. -/
private def colB (M : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) : Matrix (Fin (k + m)) (Fin k) ℝ :=
  Matrix.of fun i j ↦ M i (Fin.castAdd m j)

/-- The matrix whose graph is the column span. -/
private noncomputable def gph (G : Matrix (Fin (k + m)) (Fin k) ℝ) : Fin m → Fin k → ℝ :=
  fun i j ↦ (loB G * (upB G)⁻¹) i j

/-- The column span is not a graph, or its matrix lies in `N`. -/
private def bad (N : Set (Fin m → Fin k → ℝ)) (G : Matrix (Fin (k + m)) (Fin k) ℝ) : Prop :=
  (upB G).det = 0 ∨ gph G ∈ N

private lemma upB_mul (G : Matrix (Fin (k + m)) (Fin k) ℝ) (R : Matrix (Fin k) (Fin k) ℝ) :
    upB (G * R) = upB G * R := by
  ext i j; simp [upB, Matrix.mul_apply]

private lemma loB_mul (G : Matrix (Fin (k + m)) (Fin k) ℝ) (R : Matrix (Fin k) (Fin k) ℝ) :
    loB (G * R) = loB G * R := by
  ext i j; simp [loB, Matrix.mul_apply]

private lemma mul_colB (Q M : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) :
    Q * colB M = colB (Q * M) := by
  ext i j; simp [colB, Matrix.mul_apply]

private lemma gph_mul (G : Matrix (Fin (k + m)) (Fin k) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (hR : R.det ≠ 0) : gph (G * R) = gph G := by
  have h : loB (G * R) * (upB (G * R))⁻¹ = loB G * (upB G)⁻¹ := by
    rw [upB_mul, loB_mul, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc R,
      Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hR), Matrix.one_mul]
  funext i j
  exact congrFun (congrFun h i) j

private lemma bad_mul (N : Set (Fin m → Fin k → ℝ)) (G : Matrix (Fin (k + m)) (Fin k) ℝ)
    (R : Matrix (Fin k) (Fin k) ℝ) (hR : R.det ≠ 0) : bad N (G * R) ↔ bad N G := by
  unfold bad
  rw [gph_mul G R hR, upB_mul, Matrix.det_mul, mul_eq_zero, or_iff_left hR]

/-! ### The space of pairs of blocks -/

/-- Put two blocks on top of each other. -/
private def joinB (p : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ)) :
    Matrix (Fin (k + m)) (Fin k) ℝ :=
  Matrix.of fun i j ↦ Fin.append (fun a ↦ p.1 a j) (fun a ↦ p.2 a j) i

/-- Cut a matrix into its two blocks. -/
private def cutB (G : Matrix (Fin (k + m)) (Fin k) ℝ) :
    (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ) :=
  (fun i j ↦ G (Fin.castAdd m i) j, fun i j ↦ G (Fin.natAdd k i) j)

private lemma join_cut (G : Matrix (Fin (k + m)) (Fin k) ℝ) : joinB (cutB G) = G := by
  ext i j
  refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i <;> simp [joinB, cutB]

private lemma cut_join (p : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ)) :
    cutB (joinB p) = p := by
  refine Prod.ext ?_ ?_ <;> funext i j <;> simp [joinB, cutB]

private lemma join_add (p q : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ)) :
    joinB (p + q) = joinB p + joinB q := by
  ext i j
  refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i <;> simp [joinB]

private lemma join_smul (c : ℝ) (p : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ)) :
    joinB (c • p) = c • joinB p := by
  ext i j
  refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i <;> simp [joinB]

private lemma upB_join (p : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ)) :
    upB (joinB p) = Matrix.of p.1 := by
  ext i j; simp [joinB, upB]

private lemma loB_join (p : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ)) :
    loB (joinB p) = Matrix.of p.2 := by
  ext i j; simp [joinB, loB]

/-- Left multiplication on pairs of blocks. -/
private def act (M : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) :
    ((Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ)) →ₗ[ℝ]
      ((Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ)) where
  toFun p := cutB (M * joinB p)
  map_add' p q := by rw [join_add, Matrix.mul_add]; rfl
  map_smul' c p := by rw [join_smul, Matrix.mul_smul]; rfl

private lemma act_act (M N : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) (h : M * N = 1)
    (p : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ)) : act M (act N p) = p := by
  change cutB (M * joinB (cutB (N * joinB p))) = p
  rw [join_cut, ← Matrix.mul_assoc, h, Matrix.one_mul, cut_join]

/-- Right multiplication on `m × k` matrices. -/
private def rmul (R : Matrix (Fin k) (Fin k) ℝ) :
    (Fin m → Fin k → ℝ) →ₗ[ℝ] (Fin m → Fin k → ℝ) where
  toFun A := fun i j ↦ (Matrix.of A * R) i j
  map_add' A B := by
    funext i j
    simp [Matrix.mul_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c A := by
    funext i j
    simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]

private lemma rmul_rmul (R S : Matrix (Fin k) (Fin k) ℝ) (h : R * S = 1)
    (A : Fin m → Fin k → ℝ) : rmul S (rmul R A) = A := by
  have h1 : Matrix.of A * R * S = Matrix.of A := by rw [Matrix.mul_assoc, h, Matrix.mul_one]
  funext i j
  exact congrFun (congrFun h1 i) j

/-! ### Measurability -/

private lemma measurableSet_bad {α : Type*} [MeasurableSpace α]
    (F : α → Matrix (Fin (k + m)) (Fin k) ℝ) (hF : ∀ i j, Measurable fun a ↦ F a i j)
    {N : Set (Fin m → Fin k → ℝ)} (hN : MeasurableSet N) : MeasurableSet {a | bad N (F a)} := by
  have hU : Measurable fun a ↦ (fun i j ↦ F a (Fin.castAdd m i) j : Fin k → Fin k → ℝ) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ hF _ _
  have hd : Measurable fun a ↦ (upB (F a)).det := by
    have hc : Continuous fun A : Fin k → Fin k → ℝ ↦ (Matrix.of A).det :=
      Continuous.matrix_det continuous_id
    exact hc.measurable.comp hU
  have hadj : ∀ i j, Measurable fun a ↦ (upB (F a)).adjugate i j := by
    intro i j
    have hc : Continuous fun A : Fin k → Fin k → ℝ ↦ (Matrix.of A).adjugate i j :=
      (Continuous.matrix_adjugate continuous_id).matrix_elem i j
    exact hc.measurable.comp hU
  have hg : Measurable fun a ↦ gph (F a) := by
    refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ?_
    have he : (fun a ↦ gph (F a) i j) = fun a ↦
        ∑ l, F a (Fin.natAdd k i) l * (((upB (F a)).det)⁻¹ * (upB (F a)).adjugate l j) := by
      funext a
      simp [gph, Matrix.mul_apply, Matrix.inv_def, loB]
    rw [he]
    exact Finset.measurable_fun_sum _ fun l _ ↦ (hF _ _).mul (hd.inv.mul (hadj l j))
  exact (measurableSet_eq_fun hd measurable_const).union (hg hN)

private lemma measurable_join (i : Fin (k + m)) (j : Fin k) :
    Measurable fun p : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ) ↦ joinB p i j := by
  refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i
  · have h : (fun p : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ) ↦ joinB p (Fin.castAdd m a) j) =
        fun p ↦ p.1 a j := by funext p; simp [joinB]
    rw [h]
    exact (measurable_pi_apply j).comp ((measurable_pi_apply a).comp measurable_fst)
  · have h : (fun p : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ) ↦ joinB p (Fin.natAdd k a) j) =
        fun p ↦ p.2 a j := by funext p; simp [joinB]
    rw [h]
    exact (measurable_pi_apply j).comp ((measurable_pi_apply a).comp measurable_snd)

/-! ### Null sets for Lebesgue measure -/

/-- Almost every square matrix is invertible. -/
private lemma ae_det_ne_zero (k : ℕ) :
    ∀ᵐ A : Fin k → Fin k → ℝ, (Matrix.of A).det ≠ 0 := by
  have hcont : Continuous fun x : (Fin k → Fin k → ℝ) × ℝ ↦
      (Matrix.of x.1 + x.2 • (1 : Matrix (Fin k) (Fin k) ℝ)).det := by
    refine Continuous.matrix_det (Continuous.add ?_ ?_)
    · exact (continuous_fst : Continuous fun x : (Fin k → Fin k → ℝ) × ℝ ↦ x.1)
    · exact continuous_snd.smul continuous_const
  have hS : MeasurableSet {x : (Fin k → Fin k → ℝ) × ℝ |
      (Matrix.of x.1 + x.2 • (1 : Matrix (Fin k) (Fin k) ℝ)).det ≠ 0} :=
    (measurableSet_eq_fun hcont.measurable measurable_const).compl
  have h1 : ∀ᵐ A : Fin k → Fin k → ℝ, ∀ᵐ t : ℝ,
      (Matrix.of A + t • (1 : Matrix (Fin k) (Fin k) ℝ)).det ≠ 0 := by
    refine Eventually.of_forall fun A ↦ ?_
    have hfin := Polynomial.finite_setOfPred_isRoot
      (Matrix.charpoly_monic (-(Matrix.of A : Matrix (Fin k) (Fin k) ℝ))).ne_zero
    refine ae_iff.2 (measure_mono_null (fun t ht ↦ ?_) (hfin.measure_zero volume))
    have ht' : (Matrix.of A + t • (1 : Matrix (Fin k) (Fin k) ℝ)).det = 0 := not_not.1 ht
    change Polynomial.eval t (Matrix.charpoly (-(Matrix.of A : Matrix (Fin k) (Fin k) ℝ))) = 0
    have he : Matrix.scalar (Fin k) t - -(Matrix.of A : Matrix (Fin k) (Fin k) ℝ) =
        Matrix.of A + t • (1 : Matrix (Fin k) (Fin k) ℝ) := by
      ext i j
      simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, add_comm]
    rw [Matrix.eval_charpoly, he]
    exact ht'
  obtain ⟨t, ht⟩ := ((Measure.ae_ae_comm hS).1 h1).exists
  have h2 := (measurePreserving_add_right (volume : Measure (Fin k → Fin k → ℝ))
    (fun i j ↦ -(t • (1 : Matrix (Fin k) (Fin k) ℝ)) i j)).quasiMeasurePreserving.ae ht
  filter_upwards [h2] with A hA
  have hA' : (Matrix.of (A + fun i j ↦ -(t • (1 : Matrix (Fin k) (Fin k) ℝ)) i j) +
      t • (1 : Matrix (Fin k) (Fin k) ℝ)).det ≠ 0 := hA
  have he : (Matrix.of (A + fun i j ↦ -(t • (1 : Matrix (Fin k) (Fin k) ℝ)) i j) +
      t • (1 : Matrix (Fin k) (Fin k) ℝ)) = Matrix.of A := by
    ext i j; simp
  rwa [he] at hA'

private lemma ae_not_bad {N : Set (Fin m → Fin k → ℝ)} (hN : MeasurableSet N)
    (h0 : volume N = 0) :
    ∀ᵐ p : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ), ¬ bad N (joinB p) := by
  have hS : MeasurableSet {p : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ) | ¬ bad N (joinB p)} :=
    (measurableSet_bad joinB measurable_join hN).compl
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae hS]
  filter_upwards [ae_det_ne_zero k] with A hA
  have hu : IsUnit (Matrix.of A).det := isUnit_iff_ne_zero.mpr hA
  let e : (Fin m → Fin k → ℝ) ≃ₗ[ℝ] (Fin m → Fin k → ℝ) :=
    LinearEquiv.ofLinear (rmul (Matrix.of A)⁻¹) (rmul (Matrix.of A))
      (LinearMap.ext fun B ↦ rmul_rmul _ _ (Matrix.mul_nonsing_inv _ hu) B)
      (LinearMap.ext fun B ↦ rmul_rmul _ _ (Matrix.nonsing_inv_mul _ hu) B)
  have h1 : volume (e ⁻¹' N) = 0 := by
    rw [Measure.addHaar_preimage_linearEquiv, h0, mul_zero]
  have h2 : ∀ᵐ B : Fin m → Fin k → ℝ, B ∉ e ⁻¹' N := measure_eq_zero_iff_ae_notMem.1 h1
  filter_upwards [h2] with B hB hbad
  rcases hbad with h | h
  · rw [upB_join] at h
    exact hA h
  · apply hB
    have he : gph (joinB (A, B)) = e B := by
      unfold gph
      rw [upB_join, loB_join]
      rfl
    rw [he] at h
    exact h

/-- Lebesgue measure on matrices is an additive Haar measure. -/
private lemma haar_mat (a b : ℕ) :
    (volume : Measure (Fin a → Fin b → ℝ)).IsAddHaarMeasure := by
  haveI h1 : (volume : Measure (Fin b → ℝ)).IsAddHaarMeasure := isAddHaarMeasure_volume_pi (Fin b)
  first
    | infer_instance
    | exact Measure.pi.isAddHaarMeasure (fun _ : Fin a ↦ (volume : Measure (Fin b → ℝ)))
    | exact @Measure.pi.isAddHaarMeasure _ _ _ _ (fun _ : Fin a ↦ (volume : Measure (Fin b → ℝ)))
        _ _ _ (fun _ ↦ h1) _

/-- Lebesgue measure on pairs of blocks is an additive Haar measure. -/
private lemma haar_pair (k m : ℕ) :
    (volume : Measure ((Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ))).IsAddHaarMeasure := by
  haveI h1 := haar_mat k k
  haveI h2 := haar_mat m k
  first
    | (have h3 := Measure.prod.instIsAddHaarMeasure
        (volume : Measure (Fin k → Fin k → ℝ)) (volume : Measure (Fin m → Fin k → ℝ))
       exact h3)
    | (have h3 := @Measure.prod.instIsAddHaarMeasure _ _ _ _ _ _ _ _
        (volume : Measure (Fin k → Fin k → ℝ)) (volume : Measure (Fin m → Fin k → ℝ))
        h1 h2 _ _ _
       exact h3)
    | infer_instance
    | (rw [Measure.volume_eq_prod]; infer_instance)

private lemma ae_not_bad_act {N : Set (Fin m → Fin k → ℝ)} (hN : MeasurableSet N)
    (h0 : volume N = 0) (Q Q' : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) (h : Q * Q' = 1)
    (h' : Q' * Q = 1) :
    ∀ᵐ p : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ), ¬ bad N (Q * joinB p) := by
  let e : ((Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ)) ≃ₗ[ℝ]
      ((Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ)) :=
    LinearEquiv.ofLinear (act Q) (act Q') (LinearMap.ext fun p ↦ act_act _ _ h p)
      (LinearMap.ext fun p ↦ act_act _ _ h' p)
  haveI : (volume : Measure ((Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ))).IsAddHaarMeasure :=
    haar_pair k m
  have h1 : volume {p : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ) | bad N (joinB p)} = 0 :=
    measure_eq_zero_iff_ae_notMem.2 (ae_not_bad hN h0)
  have h2 : volume (e ⁻¹' {p | bad N (joinB p)}) = 0 := by
    rw [Measure.addHaar_preimage_linearEquiv, h1, mul_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with p hp hbad
  apply hp
  change bad N (joinB (cutB (Q * joinB p)))
  rwa [join_cut]
/-! ### Orthogonal matrices -/

/-- `QR` decomposition for the first `k` columns. -/
private lemma exists_qr (G : Matrix (Fin (k + m)) (Fin k) ℝ) :
    ∃ Q : Matrix.orthogonalGroup (Fin (k + m)) ℝ, ∃ R : Matrix (Fin k) (Fin k) ℝ,
      G = colB (Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) * R := by
  let f : Fin (k + m) → E (k + m) :=
    Fin.append (fun l ↦ WithLp.toLp 2 (fun i ↦ G i l)) (fun _ ↦ 0)
  have hf : ∀ l : Fin k, f (Fin.castAdd m l) = WithLp.toLp 2 (fun i ↦ G i l) :=
    fun l ↦ Fin.append_left _ _ l
  have hc : Module.finrank ℝ (E (k + m)) = Fintype.card (Fin (k + m)) := by simp
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis hc f
  have hb : ∀ i j, ∑ a, b i a * b j a = if i = j then (1 : ℝ) else 0 := by
    intro i j
    rw [← orthonormal_iff_ite.1 b.orthonormal i j, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [mul_comm]
  refine ⟨⟨Matrix.of fun i j ↦ b j i, ?_⟩,
    Matrix.of fun j l ↦ inner ℝ (b (Fin.castAdd m j)) (f (Fin.castAdd m l)), ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← hb i j]
    rfl
  · ext i l
    have h1 := congrArg (fun x : E (k + m) ↦ x i) (b.sum_repr' (f (Fin.castAdd m l)))
    have h2 : ∑ j, inner ℝ (b j) (f (Fin.castAdd m l)) * b j i = G i l := by
      rw [hf] at h1 ⊢
      first
        | simpa only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using h1
        | simpa using h1
    have h3 : ∀ j : Fin m,
        inner ℝ (b (Fin.natAdd k j)) (f (Fin.castAdd m l)) = (0 : ℝ) := fun j ↦
      InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular hc f
        (by rw [Fin.lt_def]; simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)
    rw [← h2, Fin.sum_univ_add, Matrix.mul_apply]
    simp only [h3, zero_mul, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- On a compact group, null sets of a left Haar measure are invariant from the right. -/
private lemma null_of_right_translate {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (g : G) {S : Set G} (hS : MeasurableSet S)
    (h : μ ((fun x ↦ x * g) ⁻¹' S) = 0) : μ S = 0 := by
  have h1 : (μ.map fun x ↦ x * g) S = 0 := by
    rw [Measure.map_apply (measurable_mul_const g) hS, h]
  haveI : (μ.map fun x ↦ x * g).IsHaarMeasure := Measure.isHaarMeasure_map_mul_right μ g
  have h2 := congrArg (fun r : Measure G ↦ r S)
    (Measure.isMulInvariant_eq_smul_of_compactSpace μ (μ.map fun x ↦ x * g))
  have h3 : μ S = (Measure.haarScalarFactor μ (μ.map fun x ↦ x * g) •
    (μ.map fun x ↦ x * g)) S := h2
  rw [h3, Measure.smul_apply, h1, smul_zero]

/-- For almost every rotation the first `k` columns span a graph over a matrix outside `N`. -/
private lemma haar_bad {N : Set (Fin m → Fin k → ℝ)} (hN : MeasurableSet N) (h0 : volume N = 0) :
    Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts
      (Matrix.orthogonalGroup (Fin (k + m)) ℝ))
      {Q | bad N (colB (Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ))} = 0 := by
  set μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts
      (Matrix.orthogonalGroup (Fin (k + m)) ℝ)) with hμ
  have hent : ∀ i j, Measurable fun Q : Matrix.orthogonalGroup (Fin (k + m)) ℝ ↦
      (Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) i j := fun i j ↦
    (continuous_subtype_val.matrix_elem i j).measurable
  have hS : MeasurableSet {x : Matrix.orthogonalGroup (Fin (k + m)) ℝ ×
      ((Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ)) |
      ¬ bad N ((x.1 : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) * joinB x.2)} := by
    refine (measurableSet_bad (fun x : Matrix.orthogonalGroup (Fin (k + m)) ℝ ×
      ((Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ)) ↦
        (x.1 : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) * joinB x.2) (fun i j ↦ ?_) hN).compl
    simp only [Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun l _ ↦
      ((hent i l).comp measurable_fst).mul ((measurable_join l j).comp measurable_snd)
  haveI hHaar : μ.IsHaarMeasure := by
    first
      | infer_instance
      | exact Measure.isHaarMeasure_haarMeasure _
  have h1 : ∀ᵐ (Q : Matrix.orthogonalGroup (Fin (k + m)) ℝ) ∂μ,
      ∀ᵐ p : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ),
      ¬ bad N ((Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) * joinB p) :=
    Eventually.of_forall fun Q ↦ ae_not_bad_act hN h0 _
      (Matrix.transpose (Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ))
      ((Matrix.mem_orthogonalGroup_iff _ _).1 Q.2) ((Matrix.mem_orthogonalGroup_iff' _ _).1 Q.2)
  haveI : (volume : Measure ((Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ))).IsAddHaarMeasure :=
    haar_pair k m
  have h2 : ∀ᵐ p : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ),
      ∀ᵐ (Q : Matrix.orthogonalGroup (Fin (k + m)) ℝ) ∂μ,
      ¬ bad N ((Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) * joinB p) :=
    (Measure.ae_ae_comm (μ := μ)
      (ν := (volume : Measure ((Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ))))
      (p := fun (Q : Matrix.orthogonalGroup (Fin (k + m)) ℝ)
        (p : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ)) ↦
          ¬ bad N ((Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) * joinB p)) hS).1 h1
  obtain ⟨p, hp1, hp2⟩ := ((ae_not_bad hN h0).and h2).exists
  obtain ⟨Q', R, hQR⟩ := exists_qr (joinB p)
  have hR : R.det ≠ 0 := by
    intro hR
    have hdet : (upB (joinB p)).det = 0 := by
      rw [hQR, upB_mul, Matrix.det_mul, hR, mul_zero]
    exact hp1 (Or.inl hdet)
  have hp3 : μ {Q : Matrix.orthogonalGroup (Fin (k + m)) ℝ |
      ¬ ¬ bad N ((Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) * joinB p)} = 0 := ae_iff.1 hp2
  refine null_of_right_translate μ Q'
    (measurableSet_bad (fun Q : Matrix.orthogonalGroup (Fin (k + m)) ℝ ↦
      colB (Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ))
      (fun i j ↦ hent i (Fin.castAdd m j)) hN) ?_
  refine measure_mono_null (fun Q hQ ↦ ?_) hp3
  have hQ' : bad N (colB ((Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) * Q')) := hQ
  have hQ2 : bad N ((Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) * joinB p) := by
    rw [hQR, ← Matrix.mul_assoc, bad_mul N _ R hR, mul_colB]
    exact hQ'
  exact not_not.2 hQ2

/-! ### Planes and their projections -/

/-- The columns of a matrix as vectors. -/
private noncomputable def qc (Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) (l : Fin k) : E (k + m) :=
  WithLp.toLp 2 fun i ↦ Q i (Fin.castAdd m l)

private lemma rotate_span (Q : Matrix.orthogonalGroup (Fin (k + m)) ℝ) :
    (rotate Q (stdSubspace (k + m) k (Nat.le_add_right k m))).1 =
      Submodule.span ℝ (range (qc (k := k) (m := m)
        (Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ))) := by
  change Submodule.map (Matrix.toEuclideanLin (Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ))
    (Submodule.span ℝ (range fun i : Fin k ↦
      (EuclideanSpace.single (Fin.castLE (Nat.le_add_right k m) i) (1 : ℝ) : E (k + m)))) = _
  rw [Submodule.map_span, ← range_comp]
  congr 2
  funext l
  ext i
  have h : Fin.castLE (Nat.le_add_right k m) l = Fin.castAdd m l := rfl
  simp [qc, h, Matrix.toLpLin_apply]

private lemma qc_inner (Q : Matrix.orthogonalGroup (Fin (k + m)) ℝ) (a b : Fin k) :
    inner ℝ (qc (m := m) (Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) a)
      (qc (Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) b) = if a = b then (1 : ℝ) else 0 := by
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' _ _).1 Q.2)
    (Fin.castAdd m a)) (Fin.castAdd m b)
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [Fin.castAdd_inj] at h
  rw [← h, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [qc, mul_comm]

private lemma proj_rotate (Q : Matrix.orthogonalGroup (Fin (k + m)) ℝ) (x : E (k + m)) :
    (rotate Q (stdSubspace (k + m) k (Nat.le_add_right k m))).1.starProjection x =
      ∑ l, inner ℝ (qc (k := k) (m := m) (Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) l) x •
        qc (Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) l := by
  have hs := rotate_span Q
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [hs]
    exact Submodule.sum_mem _ fun l _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self l))
  · intro w hw
    rw [hs] at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a, rfl⟩ := hw
      rw [inner_sub_left, sum_inner]
      simp only [real_inner_smul_left, qc_inner, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [real_inner_comm, sub_self]
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [real_inner_smul_right, hx, mul_zero]

/-- The first `k` columns of the matrix of the orthogonal projection onto `V`. -/
private noncomputable def pc (V : Gr (k + m) k) : Matrix (Fin (k + m)) (Fin k) ℝ :=
  Matrix.of fun i j ↦ (V.1.starProjection (EuclideanSpace.single (Fin.castAdd m j) (1 : ℝ))) i

private lemma pc_rotate (Q : Matrix.orthogonalGroup (Fin (k + m)) ℝ) :
    pc (rotate Q (stdSubspace (k + m) k (Nat.le_add_right k m))) =
      colB (Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) *
        (upB (colB (Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ))).transpose := by
  ext i j
  have h : pc (rotate Q (stdSubspace (k + m) k (Nat.le_add_right k m))) i j =
      ((rotate Q (stdSubspace (k + m) k (Nat.le_add_right k m))).1.starProjection
        (EuclideanSpace.single (Fin.castAdd m j) (1 : ℝ))) i := rfl
  rw [h, proj_rotate, Matrix.mul_apply]
  simp [qc, colB, upB, EuclideanSpace.inner_single_right, mul_comm]

private lemma measurable_rotate :
    Measurable fun Q : Matrix.orthogonalGroup (Fin (k + m)) ℝ ↦
      rotate Q (stdSubspace (k + m) k (Nat.le_add_right k m)) := by
  refine Measurable.of_comap_le ?_
  have hq : ∀ l : Fin k, Continuous fun Q : Matrix.orthogonalGroup (Fin (k + m)) ℝ ↦
      qc (m := m) (Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) l := fun l ↦
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ continuous_subtype_val.matrix_elem i (Fin.castAdd m l))
  have hp : Continuous fun Q : Matrix.orthogonalGroup (Fin (k + m)) ℝ ↦
      (rotate Q (stdSubspace (k + m) k (Nat.le_add_right k m))).1.starProjection := by
    refine continuous_clm_apply.2 fun y ↦ ?_
    simp only [proj_rotate]
    refine continuous_finsetSum _ fun l _ ↦ ?_
    have h1 : Continuous fun Q : Matrix.orthogonalGroup (Fin (k + m)) ℝ ↦
        (inner ℝ (qc (m := m) (Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) l) y : ℝ) := by
      first
        | exact Continuous.inner (𝕜 := ℝ) (hq l) continuous_const
        | exact (hq l).inner continuous_const
        | exact (innerSL ℝ).flip y |>.continuous.comp (hq l)
    first
      | exact h1.fun_smul (hq l)
      | exact h1.smul (hq l)
      | exact continuous_smul.comp (h1.prodMk (hq l))
  have hm : Measurable fun Q : Matrix.orthogonalGroup (Fin (k + m)) ℝ ↦
      (rotate Q (stdSubspace (k + m) k (Nat.le_add_right k m))).1.starProjection := hp.measurable
  change MeasurableSpace.comap _ (MeasurableSpace.comap
    (fun V : Gr (k + m) k ↦ V.1.starProjection) (borel (E (k + m) →L[ℝ] E (k + m)))) ≤ _
  rw [MeasurableSpace.comap_comp]
  exact hm.comap_le

private lemma measurable_pc (i : Fin (k + m)) (j : Fin k) :
    Measurable fun V : Gr (k + m) k ↦ pc V i j := by
  have h1 : Measurable fun V : Gr (k + m) k ↦ V.1.starProjection :=
    Measurable.of_comap_le le_rfl
  have h2 : Continuous fun L : E (k + m) →L[ℝ] E (k + m) ↦
      (L (EuclideanSpace.single (Fin.castAdd m j) (1 : ℝ))) i := by fun_prop
  exact h2.measurable.comp h1

/-! ### Graphs -/

/-- If the projection has an invertible corner, the plane is the graph of `gph (pc V)`. -/
private lemma glue_mem_iff (V : Gr (k + m) k) (hV : (upB (pc V)).det ≠ 0) (z : Z k m) :
    glue k m z ∈ V.1 ↔ z.2 = Matrix.toEuclideanLin (Matrix.of (gph (pc V))) z.1 := by
  have hu : IsUnit (upB (pc V)).det := isUnit_iff_ne_zero.mpr hV
  let A : E k →ₗ[ℝ] E m := Matrix.toEuclideanLin (Matrix.of (gph (pc V)))
  let γ : E k →ₗ[ℝ] E (k + m) :=
    (glue k m).toLinearEquiv.toLinearMap ∘ₗ LinearMap.prod LinearMap.id A
  have hγ : ∀ u, γ u = glue k m (u, A u) := fun u ↦ rfl
  have hinj : Function.Injective γ := by
    intro u v huv
    rw [hγ, hγ] at huv
    exact congrArg Prod.fst ((glue k m).injective huv)
  have hle : LinearMap.range γ ≤ V.1 := by
    rintro _ ⟨u, rfl⟩
    set c : Fin k → ℝ := Matrix.mulVec (upB (pc V))⁻¹ (fun i ↦ u i) with hc
    have hw : V.1.starProjection
        (∑ j, c j • (EuclideanSpace.single (Fin.castAdd m j) (1 : ℝ) : E (k + m))) = γ u := by
      have hP : ∀ i, (V.1.starProjection
          (∑ j, c j • (EuclideanSpace.single (Fin.castAdd m j) (1 : ℝ) : E (k + m)))) i =
          ∑ j, pc V i j * c j := by
        intro i
        rw [map_sum]
        simp [pc, mul_comm]
      have h1 : Matrix.mulVec (upB (pc V)) c = fun i ↦ u i := by
        rw [hc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
      have h2 : Matrix.mulVec (loB (pc V)) c = fun i ↦ A u i := by
        rw [hc, Matrix.mulVec_mulVec]
        rfl
      ext i
      rw [hP, hγ]
      refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i
      · have h3 : (glue k m (u, A u)) (Fin.castAdd m a) = u a :=
          Fin.append_left (fun i ↦ u i) (fun i ↦ A u i) a
        rw [h3]
        exact congrFun h1 a
      · have h3 : (glue k m (u, A u)) (Fin.natAdd k a) = A u a :=
          Fin.append_right (fun i ↦ u i) (fun i ↦ A u i) a
        rw [h3]
        exact congrFun h2 a
    rw [← hw]
    exact Submodule.starProjection_apply_mem _ _
  have heq : LinearMap.range γ = V.1 := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [LinearMap.finrank_range_of_inj hinj, V.2]
    simp
  rw [← heq]
  constructor
  · rintro ⟨u, hu'⟩
    rw [hγ] at hu'
    have h := (glue k m).injective hu'
    subst h
    rfl
  · intro h
    have h' : ((z.1, A z.1) : Z k m) = z := Prod.ext rfl h.symm
    exact ⟨z.1, (hγ z.1).trans (congrArg (fun y ↦ glue k m y) h')⟩

private lemma section_eq (V : Gr (k + m) k) (A : Mat k m)
    (hV : ∀ z : Z k m, glue k m z ∈ V.1 ↔ z.2 = Matrix.toEuclideanLin A z.1)
    (K : Set (E (k + m))) :
    singletonSection K V.1 = glue k m '' sing A (glue k m ⁻¹' K) := by
  have hPA : ∀ z w : Z k m, PA A w = PA A z ↔ glue k m (w - z) ∈ V.1 := by
    intro z w
    have e : PA A w - PA A z = (w - z).2 - Matrix.toEuclideanLin A (w - z).1 := by
      simp only [PA, Prod.fst_sub, Prod.snd_sub, map_sub]
      abel
    rw [hV, ← sub_eq_zero (a := PA A w) (b := PA A z), e, sub_eq_zero]
  ext x
  obtain ⟨z, rfl⟩ := (glue k m).surjective x
  rw [(glue k m).injective.mem_set_image]
  constructor
  · rintro ⟨hz, hs⟩
    refine ⟨hz, fun w hw hwz ↦ ?_⟩
    have h1 : glue k m w ∈ ((fun v ↦ glue k m z + v) '' (V.1 : Set (E (k + m)))) ∩ K :=
      ⟨⟨glue k m (w - z), (hPA z w).1 hwz, by simp [map_sub]⟩, hw⟩
    rw [hs] at h1
    exact (glue k m).injective h1
  · rintro ⟨hz, hs⟩
    refine ⟨hz, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨⟨v, hv, rfl⟩, hK⟩
      obtain ⟨t, rfl⟩ := (glue k m).surjective v
      have h1 : glue k m (z + t) ∈ K := by rw [map_add]; exact hK
      have h2 : PA A (z + t) = PA A z := (hPA z (z + t)).2 (by rw [add_sub_cancel_left]; exact hv)
      have h3 := hs (z + t) h1 h2
      change glue k m z + glue k m t = glue k m z
      rw [← map_add, h3]
    · rintro _ rfl
      exact ⟨⟨0, V.1.zero_mem, add_zero _⟩, hz⟩

/-- Almost every plane is the graph of a matrix outside a given null set. -/
theorem ae_graph (k m : ℕ) {N₀ : Set (Mat k m)} (hN₀ : volume N₀ = 0) :
    ∀ᵐ V ∂grassmannian (k + m) k (Nat.le_add_right k m), ∃ A : Mat k m, A ∉ N₀ ∧
      ∀ z : Z k m, glue k m z ∈ V.1 ↔ z.2 = Matrix.toEuclideanLin A z.1 := by
  have h' : (volume : Measure (Fin m → Fin k → ℝ)) {A | (Matrix.of A : Mat k m) ∈ N₀} = 0 := hN₀
  obtain ⟨N, hsub, hN, h0⟩ := exists_measurable_superset_of_null h'
  have hT : MeasurableSet {V : Gr (k + m) k | bad N (pc V)} :=
    measurableSet_bad pc measurable_pc hN
  have hnull : grassmannian (k + m) k (Nat.le_add_right k m)
      {V : Gr (k + m) k | bad N (pc V)} = 0 := by
    unfold grassmannian
    rw [Measure.map_apply measurable_rotate hT]
    refine measure_mono_null (fun Q hQ ↦ ?_) (haar_bad hN h0)
    have hQ' : bad N (pc (rotate Q (stdSubspace (k + m) k (Nat.le_add_right k m)))) := hQ
    change bad N (colB (Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ))
    by_cases hd : (upB (colB (Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ))).det = 0
    · exact Or.inl hd
    · rw [pc_rotate, bad_mul N _ _ (by rwa [Matrix.det_transpose])] at hQ'
      exact hQ'
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with V hV
  have hd : (upB (pc V)).det ≠ 0 := fun h1 ↦ hV (Or.inl h1)
  exact ⟨Matrix.of (gph (pc V)), fun h1 ↦ hV (Or.inr (hsub h1)), glue_mem_iff V hd⟩

/-- A dimension bound for almost every matrix gives the bound for almost every plane. -/
theorem chart_transfer (k m : ℕ) (K : Set (E (k + m))) (b : ℝ≥0∞)
    (h : ∀ᵐ A : Mat k m, dimH (sing A (glue k m ⁻¹' K)) ≤ b) :
    ∀ᵐ V ∂grassmannian (k + m) k (Nat.le_add_right k m), dimH (singletonSection K V.1) ≤ b := by
  filter_upwards [ae_graph k m (ae_iff.1 h)] with V hV
  obtain ⟨A, hA, hg⟩ := hV
  rw [section_eq V A hg K, ContinuousLinearEquiv.dimH_image]
  by_contra hcon
  exact hA hcon

end KPlane
