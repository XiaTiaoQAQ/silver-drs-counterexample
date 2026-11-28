import EndToEndCounterexample.Growth

/-! # An end-to-end refutation of DRS Conjecture 5.6

Abbaszadehpeivasti–Zamani, arXiv:2509.06676v2, §§2 and 5.1.
The main theorem uses standard Euclidean space, a finite affine maximum, its
global Moreau envelope, and both unrestricted proximal minimizations. Index
zero corresponds to the paper's first query. -/
namespace SilverDR.Counterexample
noncomputable section
open scoped RealInnerProductSpace
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact finite max-affine representation, including the offsets of the planes. -/
def FiniteMaxAffine (g : E → ℝ) : Prop :=
  ∃ A : Finset (E × ℝ), ∃ h : A.Nonempty, ∀ x, g x = A.sup' h (fun q => ⟪q.1,x⟫ - q.2)

theorem table_finiteMaxAffine (m : ℕ) (rows : List Row) : FiniteMaxAffine (tableMax m rows) := by
  classical
  let plane := fun i : PlaneIndex m rows => (slope m rows i,interceptCost m rows i)
  exact ⟨Finset.univ.image plane,Finset.univ_nonempty.image plane,
    fun x => Finset.sup'_comp_eq_image Finset.univ_nonempty (f := plane) (fun q => ⟪q.1,x⟫ - q.2)⟩

theorem unit_step_admissible : (0:ℝ) < 1 ∧ (1:ℝ) < (2*Real.sqrt 2-1)/(9/5) := by
  refine ⟨zero_lt_one,(lt_div_iff₀ (by norm_num)).2 ?_⟩
  nlinarith [sqrt_two_sq, Real.sqrt_nonneg 2]

/-- The graph of the unit proximal map in both definitions from §2. -/
def IsUnitResolvent (F : E → ℝ) (J : E → E) : Prop :=
  ∀ w z, (IsUnitProx F w z ↔ z = J w) ∧ ((∀ v, F z + ⟪w-z,v-z⟫ ≤ F v) ↔ z = J w)

private theorem exists_resolvent [FiniteDimensional ℝ E] (F : E → ℝ)
    (hc : Continuous F) (hv : ConvexOn ℝ univ F) (hn : ∀ x, 0 ≤ F x) :
    ∃ J, IsUnitResolvent F J := by
  have unique := exists_unique_unit_prox F hc hv hn
  choose J hJ using fun w => (unique w).exists
  refine ⟨J,fun w z => ?_⟩
  have graph : IsUnitProx F w z ↔ z = J w :=
    ⟨fun hz => (unique w).unique hz (hJ w),fun he => he ▸ hJ w⟩
  exact ⟨graph,(unit_prox_iff_support F hv w z).symm.trans graph⟩

/-- Global mathematical properties shared by the explicitly constructed family.
Real-valuedness gives properness. Closedness is stated for the full epigraphs. -/
structure InstanceProperties [CompleteSpace E] (f g : E → ℝ) (gradF : E → E) : Prop where
  convexF : ConvexOn ℝ univ f
  convexG : ConvexOn ℝ univ g
  closedF : IsClosed {q : E × ℝ | f q.1 ≤ q.2}
  closedG : IsClosed {q : E × ℝ | g q.1 ≤ q.2}
  polyhedral : FiniteMaxAffine g
  gradient : ∀ x, HasGradientAt f (gradF x) x
  subgradients : ∀ x p, (∀ z, f x + ⟪p,z-x⟫ ≤ f z) ↔ p = gradF x
  cocoercive : ∀ x y, (5/9:ℝ)*‖gradF x-gradF y‖^2 ≤ ⟪gradF x-gradF y,x-y⟫
  lipschitz : LipschitzWith (9/5) gradF
  minZero : IsMinOn (f+g) univ 0
  fZero : f 0 = 0
  gZero : g 0 = 0
  gradZero : gradF 0 = 0
  fixedF : IsUnitProx f 0 0
  fixedG : IsUnitProx g 0 0
  fixedDR : ∃ Jf Jg, IsUnitResolvent f Jf ∧ IsUnitResolvent g Jg ∧
    ∀ relax : ℝ, Function.IsFixedPt (fun v => v + relax • (Jg ((2:ℝ) • Jf v-v) - Jf v)) 0

/-- Section 2 states cocoercivity for every pair in the subdifferential graph. -/
theorem InstanceProperties.subgradient_cocoercive [CompleteSpace E] {f g : E → ℝ} {p : E → E}
    (h : InstanceProperties f g p) {x y u v : E}
    (hu : ∀ z, f x + ⟪u,z-x⟫ ≤ f z) (hv : ∀ z, f y + ⟪v,z-y⟫ ≤ f z) :
    (5/9:ℝ)*‖u-v‖^2 ≤ ⟪u-v,x-y⟫ := by
  rw [(h.subgradients x u).mp hu,(h.subgradients y v).mp hv]
  exact h.cocoercive x y

theorem instance_properties (m : ℕ) :
    ∃ gradF, InstanceProperties (smoothF m) (polyG m) gradF := by
  obtain ⟨p,hv,hd,hc,hl,h0,hp,hn,hgraph⟩ :=
    moreau_regular (tableMax m first) (table_continuous _ _) (table_convex _ _)
      (table_nonneg _ _) (table_zero _ first_valid)
  have hf0 : smoothF m 0 = 0 := h0
  have hg0 : polyG m 0 = 0 := table_zero m second_valid
  have hf : Continuous (smoothF m) := continuous_iff_continuousAt.mpr
    (fun x => (hd x).hasFDerivAt.continuousAt)
  have hg : Continuous (polyG m) := table_continuous _ _
  have nonnegG (z : Ambient m) : 0 ≤ polyG m z := table_nonneg _ _ _
  have pf : IsUnitProx (smoothF m) 0 0 := prox_at_support _ _ _ 0 (by simp)
    (fun z => by simpa only [hf0,inner_zero_left,add_zero] using hn z)
  have pg : IsUnitProx (polyG m) 0 0 := prox_at_support _ _ _ 0 (by simp)
    (fun z => by simpa only [hg0,inner_zero_left,add_zero] using nonnegG z)
  refine ⟨p,hv,table_convex _ _,isClosed_le (hf.comp continuous_fst) continuous_snd,
    isClosed_le (hg.comp continuous_fst) continuous_snd,table_finiteMaxAffine _ _,hd,hgraph,
    hc,hl,?_,hf0,hg0,hp,pf,pg,?_⟩
  · apply isMinOn_univ_iff.mpr
    intro z
    simpa only [Pi.add_apply,hf0,hg0,zero_add] using add_nonneg (hn z) (nonnegG z)
  · obtain ⟨Jf,hJf⟩ := exists_resolvent _ hf hv hn
    obtain ⟨Jg,hJg⟩ := exists_resolvent _ hg (table_convex _ _) nonnegG
    refine ⟨Jf,Jg,hJf,hJg,fun relax => ?_⟩
    change 0 + relax • (Jg ((2:ℝ) • Jf 0-0) - Jf 0) = 0
    simp [((hJf 0 0).1.mp pf).symm,((hJg 0 0).1.mp pg).symm]

/-- The full 2048-query witness in standard coordinates, with no premises. -/
theorem conjecture_5_6_counterexample :
    let E := EuclideanSpace ℝ (Fin 1539)
    (0:ℝ) < 1 ∧ (1:ℝ) < (2*Real.sqrt 2-1)/(9/5) ∧
    ∃ (f g : E → ℝ) (gradF : E → E) (w x y : ℕ → E),
      (∀ v, f v = sInf (Set.range (fun z => tableMax 9 first z + (9/10:ℝ)*‖v-z‖^2))) ∧
      g = tableMax 9 second ∧ FiniteMaxAffine (tableMax 9 first) ∧
      ConvexOn ℝ univ (tableMax 9 first) ∧ FiniteMaxAffine g ∧
      ConvexOn ℝ univ f ∧ ConvexOn ℝ univ g ∧
      IsClosed {q : E × ℝ | f q.1 ≤ q.2} ∧ IsClosed {q : E × ℝ | g q.1 ≤ q.2} ∧
      (∀ v, HasGradientAt f (gradF v) v) ∧
      (∀ v p, (∀ z, f v + ⟪p,z-v⟫ ≤ f z) ↔ p = gradF v) ∧
      (∀ v z, (5/9:ℝ)*‖gradF v-gradF z‖^2 ≤ ⟪gradF v-gradF z,v-z⟫) ∧
      (∀ a b p q, (∀ z, f a + ⟪p,z-a⟫ ≤ f z) → (∀ z, f b + ⟪q,z-b⟫ ≤ f z) →
        (5/9:ℝ)*‖p-q‖^2 ≤ ⟪p-q,a-b⟫) ∧ LipschitzWith (9/5) gradF ∧
      IsMinOn (f+g) univ 0 ∧ f 0 = 0 ∧ g 0 = 0 ∧ gradF 0 = 0 ∧
      IsUnitProx f 0 0 ∧ IsUnitProx g 0 0 ∧
      (∃ Jf Jg, IsUnitResolvent f Jf ∧ IsUnitResolvent g Jg ∧
        ∀ relax : ℝ, Function.IsFixedPt (fun v => v + relax • (Jg ((2:ℝ) • Jf v-v) - Jf v)) 0) ∧
      ‖w 0 - 0‖ = 1 ∧
      (∀ t < 2048, IsUnitProx f (w t) (x t) ∧ IsUnitProx g ((2:ℝ) • x t - w t) (y t)) ∧
      (∀ t < 2047, w (t+1) = w t + silverStep 11 t • (y t - x t)) ∧
      (¬ f (y 2047) + g (y 2047) - (f 0 + g 0) ≤ (1/(4*(1+Real.sqrt 2)^11))*‖w 0-0‖^2) ∧
      f (y 2047) + g (y 2047) - (f 0 + g 0) > 71 * (1/(4*(1+Real.sqrt 2)^11)) := by
  obtain ⟨p,h⟩ := instance_properties 9
  have run := actual_run 9
  refine ⟨unit_step_admissible.1,unit_step_admissible.2,smoothF 9,polyG 9,p,
    path 9 wRow,path 9 xRow,path 9 yRow,smoothF_eq 9,rfl,table_finiteMaxAffine _ _,table_convex _ _,
    h.polyhedral,h.convexF,h.convexG,h.closedF,h.closedG,h.gradient,h.subgradients,h.cocoercive,
    fun _ _ _ _ => h.subgradient_cocoercive,h.lipschitz,
    h.minZero,h.fZero,h.gZero,h.gradZero,h.fixedF,h.fixedG,h.fixedDR,run.radius,run.queries,run.updates,?_⟩
  rw [h.fZero,h.gZero,zero_add,sub_zero]
  have excess : smoothF 9 (path 9 yRow 2047) + polyG 9 (path 9 yRow 2047) >
      71 * (1 / (4*rho^11)) := (terminal_value 9) ▸ base_violation
  refine ⟨?_,excess⟩
  rw [run.radius,one_pow,mul_one]
  have hpos : 0 < 1 / (4*rho^11) := one_div_pos.mpr (mul_pos (by norm_num) (pow_pos rho_pos _))
  change ¬ _ ≤ 1/(4*rho^11)
  linarith only [hpos,excess]

/-- At every later dyadic horizon, the same local table still beats 71 times the bound. -/
theorem all_dyadic_counterexamples (m : ℕ) (hm : 9 ≤ m) :
    ∃ (gradF : Ambient m → Ambient m) (w x y : ℕ → Ambient m),
      InstanceProperties (smoothF m) (polyG m) gradF ∧
      SilverRun (m+2) (smoothF m) (polyG m) w x y ∧
      let t := 2^(m+2)-1
      smoothF m (y t) + polyG m (y t) - (smoothF m 0 + polyG m 0) >
        71 * (1/(4*rho^(m+2))) := by
  obtain ⟨p,h⟩ := instance_properties m
  refine ⟨p,path m wRow,path m xRow,path m yRow,h,actual_run m,?_⟩
  dsimp only
  rw [h.fZero,h.gZero,zero_add,sub_zero,terminal_value]
  exact later_violation m hm

/-- Along these finite-dimensional unit-radius instances the actual absolute gaps tend to +∞. -/
theorem terminal_gaps_tend_to_infinity :
    Filter.Tendsto (fun n : ℕ =>
      let m := 9+n
      let y := path m yRow (2^(m+2)-1)
      smoothF m y + polyG m y - (smoothF m 0 + polyG m 0)) Filter.atTop Filter.atTop := by
  convert gap_diverges using 1
  funext n
  obtain ⟨_,h⟩ := instance_properties (9+n)
  dsimp only
  rw [h.fZero,h.gZero,zero_add,sub_zero,terminal_value]

/-- Arbitrarily high last objective gaps with the full instance and algorithm witnesses. -/
theorem unbounded_last_objective (M : ℝ) :
    ∃ (k d : ℕ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) (gradF : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) (w x y : ℕ → EuclideanSpace ℝ (Fin d)),
      InstanceProperties f g gradF ∧ SilverRun k f g w x y ∧
      f (y (2^k-1)) + g (y (2^k-1)) - (f 0 + g 0) > M := by
  obtain ⟨n,hn⟩ := (terminal_gaps_tend_to_infinity.eventually_gt_atTop M).exists
  let m := 9+n
  obtain ⟨p,h⟩ := instance_properties m
  exact ⟨m+2,(2^m+1)*3,smoothF m,polyG m,p,path m wRow,path m xRow,path m yRow,h,actual_run m,hn⟩

#print axioms conjecture_5_6_counterexample
#print axioms all_dyadic_counterexamples
#print axioms terminal_gaps_tend_to_infinity
#print axioms unbounded_last_objective

end
end SilverDR.Counterexample
