-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Green.Local
public import OAI.NumberTheory.RankCircuits.EC.RR
public import OAI.NumberTheory.RankCircuits.EC.Weight

/-!
# Sections as functions on points

Using the theta calculus, a section of degree `m^2*d` is written
as a function after dividing by a reference section
(pullback by multiplication by `m`, to power `d`), using
its leading coefficient at its zeros. Thus arithmetic/Galois
operations on sections can be done pointwise everywhere.

We use this both with `m = 1` and with large `m`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter Function Module

variable (E : Geo) (m d : ℕ)

/-- Raise from points to the theta cover. -/
def raiseS : (Pt → ℂ) →ₗ[ℂ] (Z → ℂ) where
  toFun f x := f (pr x) * E.T.lead (m • x) ^ d
  map_add' _ _ := funext fun _ => add_mul ..
  map_smul' _ _ := funext fun _ => mul_assoc ..

lemma raiseS_apply (f x) :
    raiseS E m d f x = f (pr x) * E.T.lead (m • x) ^ d := rfl

@[simp] lemma raiseS_eq_zero (f x) :
    raiseS E m d f x = 0 ↔ f (pr x) = 0 := by simp [raiseS_apply]

def Sects : Submodule ℂ (Pt → ℂ) :=
  (E.T.space (m^2*d : ℕ) 0).comap (raiseS E m d)

lemma mem_Sects {E m d f} :
    f ∈ Sects E m d ↔ E.T.Sec (m^2*d : ℕ) 0 (raiseS E m d f) := .rfl

/-- Lower from the theta cover to points. -/
def lowerS : (Z → ℂ) →ₗ[ℂ] (Pt → ℂ) where
  toFun F P := F P.up / E.T.lead (m • P.up) ^ d
  map_add' _ _ := funext fun _ => add_div ..
  map_smul' _ _ := funext fun _ => mul_div_assoc ..

lemma lowerS_apply (F P) :
    lowerS E m d F P = F P.up / E.T.lead (m • P.up) ^ d := rfl

lemma lowerS_raiseS : LeftInverse (lowerS E m d) (raiseS E m d) :=
  fun f => funext fun P => by simp [lowerS_apply, raiseS_apply]

lemma raiseS_injective : Injective (raiseS E m d) := (lowerS_raiseS E m d).injective

variable {E m d} {F : Z → ℂ} {f g : Pt → ℂ}

lemma lowerS_pr (h : E.T.Sec (m^2*d : ℕ) 0 F) (x : Z) :
    lowerS E m d F (pr x) = F x / E.T.lead (m • x) ^ d := by
  have hp := E.T.period_lead.pull (m : ℤ)
  simp only [mul_one,natCast_zsmul] at hp
  rw [lowerS_apply, h.per.congr (pr_up (pr x)), hp.congr (pr_up (pr x))]
  push_cast
  (apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.prove
   case hx => (with_reducible repeat' first | exact _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.one 1 | apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.mul | apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.div | apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.inv | apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.nat_pow | apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.int_pow | exact _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.atom _)
   case hy => (with_reducible repeat' first | exact _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.one 1 | apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.mul | apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.div | apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.inv | apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.nat_pow | apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.int_pow | exact _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.atom _)
   · intro; ring1
   simp [div_eq_zero_iff, pow_eq_zero_iff', _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.int_pow_eq_zero,
     or_and_right, or_assoc, or_left_comm, or_comm])

lemma raiseS_lowerS (h : E.T.Sec (m^2*d : ℕ) 0 F) :
    raiseS E m d (lowerS E m d F) = F :=
  funext fun x => by simp [raiseS_apply, lowerS_pr h]

lemma Sects_lowerS (h : E.T.Sec (m^2*d : ℕ) 0 F) :
    lowerS E m d F ∈ Sects E m d := by
  rwa [mem_Sects, raiseS_lowerS h]

variable (E m d)

def sectsEquiv : (Sects E m d) ≃ₗ[ℂ] E.T.space (m^2*d : ℕ) 0 where
  toFun f := ⟨_, mem_Sects.mp f.property⟩
  map_add' _ _ := Subtype.ext (map_add ..)
  map_smul' _ _ := Subtype.ext (map_smul ..)
  invFun F := ⟨_, Sects_lowerS F.property⟩
  left_inv _ := Subtype.ext (lowerS_raiseS ..)
  right_inv F := Subtype.ext (raiseS_lowerS F.property)

instance : FiniteDimensional ℂ (Sects E m d) :=
  (sectsEquiv E m d).symm.finiteDimensional

lemma finrank_Sects (h : 0 < m^2*d) : finrank ℂ (Sects E m d) = m^2*d := by
  rw [(sectsEquiv E m d).finrank_eq, ← Nat.cast_inj (R := ℤ)]
  exact E.T.rr 0 (by exact_mod_cast h)

lemma raiseS_mul (d' f g) :
    raiseS E m (d+d') (f*g) = raiseS E m d f * raiseS E m d' g := by
  funext x
  simp only [raiseS_apply, Pi.mul_apply, pow_add]
  ring

lemma Sects.one : 1 ∈ Sects E m 0 := by
  rw [mem_Sects,mul_zero,Nat.cast_zero]
  exact (E.T.sec_const 1).congr fun x => by simp [raiseS_apply]

variable {E m d}

lemma Sects.mul {d'} (hf : f ∈ Sects E m d) (hg : g ∈ Sects E m d') :
    f*g ∈ Sects E m (d+d') := by
  rw [mem_Sects,raiseS_mul,mul_add,Nat.cast_add]
  exact ((mem_Sects.mp hf).mul (mem_Sects.mp hg)).adjust rfl (zero_add _)

lemma Sects.pow (hf : f ∈ Sects E m d) (n : ℕ) :
    f^n ∈ Sects E m (n*d) := by
  induction n with
  | zero => simpa using Sects.one E m
  | succ n ih => rw [pow_succ,Nat.succ_mul]; exact Sects.mul ih hf

lemma Sects.pull (hf : f ∈ Sects E m d) (n : ℕ) :
    (fun P => f (n • P)) ∈ Sects E (m*n) d := by
  rw [mem_Sects]
  refine (((mem_Sects.mp hf).pull_nat n).adjust (by push_cast; ring) (smul_zero n)).congr ?_
  intro x
  simp only [raiseS_apply,map_nsmul,mul_smul]

variable (E m d) (w : World)

/-- Value in the canonical metric. -/
def feeS (f : Pt → ℂ) (P : Pt) :=
  w.v (f P) * green E w (m • P) ^ d

lemma feeS_pr (f x) :
    feeS E m d w f (pr x) =
      w.v (raiseS E m d f x) / E.weight w (m^2*d : ℕ) 0 x := by
  rw [feeS,raiseS_apply,map_mul,map_pow,v_lead,E.weight_zero,map_nsmul,E.logN_nsmul]
  push_cast
  rw [mul_right_comm _ _ (E.logN ..), mul_comm _ (d:ℝ), Real.exp_nat_mul]
  (apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.prove
   case hx => (with_reducible repeat' first | exact _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.one 1 | apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.mul | apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.div | apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.inv | apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.nat_pow | apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.int_pow | exact _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.atom _)
   case hy => (with_reducible repeat' first | exact _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.one 1 | apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.mul | apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.div | apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.inv | apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.nat_pow | apply _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.int_pow | exact _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.atom _)
   · intro; ring1
   simp [div_eq_zero_iff, pow_eq_zero_iff', _root_.OAI.NumberTheory.RankCircuits.EC.Monomial.int_pow_eq_zero,
     or_and_right, or_assoc, or_left_comm, or_comm])

lemma feeS_nonneg (f P) : 0 ≤ feeS E m d w f P := by
  exact mul_nonneg (w.v.nonneg _) (pow_nonneg (green_pos ..).le _)

lemma feeS_le_iff (f P r) :
    feeS E m d w f P ≤ r ↔ w.v (f P) ≤ r / green E w (m • P) ^ d :=
  (le_div_iff₀ (pow_pos (green_pos ..) _)).symm

@[simp] lemma feeS_eq_zero (f P) :
    feeS E m d w f P = 0 ↔ f P = 0 := by
  simp [feeS, (green_pos E w _).ne']

lemma feeS_mul (d' f g P) :
    feeS E m (d+d') w (f*g) P = feeS E m d w f P * feeS E m d' w g P := by
  simp only [feeS, Pi.mul_apply, map_mul, pow_add]
  ring

lemma feeS_pow (n : ℕ) (f P) :
    feeS E m (n*d) w (f^n) P = feeS E m d w f P ^ n := by
  simp [feeS, pow_mul', mul_pow]

lemma feeS_pull (n : ℕ) (f P) :
    feeS E (m*n) d w (fun P => f (n • P)) P = feeS E m d w f (n • P) := by
  rw [feeS,feeS,mul_smul]

lemma feeS_smul (c : ℂ) (f P) :
    feeS E m d w (c • f) P = w.v c * feeS E m d w f P := by
  rw [feeS,feeS,Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc]

lemma feeS_sum {ι : Type*} (s : Finset ι) (f : ι → Pt → ℂ) (P : Pt) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i ∈ s, feeS E m d w (f i) P ≤ r) :
    feeS E m d w (∑ i ∈ s, f i) P ≤ w.loss s.card * r := by
  simp only [feeS_le_iff] at *
  rw [Finset.sum_apply,mul_div_assoc]
  exact w.v_sum _ _ (div_nonneg hr (pow_nonneg (green_pos ..).le _)) h

lemma feeS_ultra [Mist.Ultra w.v] (f g P) :
    feeS E m d w f P ≤ max (feeS E m d w g P) (feeS E m d w (f-g) P) ∧
    feeS E m d w g P ≤ max (feeS E m d w f P) (feeS E m d w (f-g) P) ∧
    feeS E m d w (f-g) P ≤ max (feeS E m d w f P) (feeS E m d w g P) := by
  simp only [feeS,Pi.sub_apply]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := DFunLike.coe (World.v w) (f P)
   let q3 := green E w (m • P)
   let q4 := q3 ^ d
   let q5 := q2 * q4
   let q6 := DFunLike.coe (World.v w) (g P)
   let q7 := q6 * q4
   let q8 := DFunLike.coe (World.v w) (f P - g P)
   let q9 := q8 * q4
   let q11 : ℝ := Tropic.Op.mul Mist.kit q2 q4
   let q12 : ℝ := Tropic.Op.mul Mist.kit q6 q4
   let q13 : ℝ := Tropic.Op.mul Mist.kit q8 q4
   let q14 : ℝ := Tropic.Op.sup Mist.kit q12 q13
   let q16 : ℝ := Tropic.Op.sup Mist.kit q11 q13
   let q17 : ℝ := Tropic.Op.sub Mist.kit q12 q16
   have q21 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q3
   have q23 := fun (q20 : ¬Tropic.Good Mist.kit true false q3) => @Iff.mp (0 < q3) (¬Tropic.Good Mist.kit true true q3) q21 (green_pos E w (m • P)) (Tropic.Step.sign_cover _ _ q20)
   have q24 := Tropic.Op.impApp _ _ (@And.left _ _ (@And.right _ _ (@Mist.powFacts q3 d))) (Classical.byContradiction q23)
   have q25 := Tropic.Step.prod_sign Mist.kit q8 q4 q13 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q24
   have q26 := Mist.Rule.bridge_nn q16 q13 false (Tropic.Op.maxY Mist.kit q11 q13) q25
   let q28 := DFunLike.coe (World.v w) (g P)
   let q29 := DFunLike.coe (World.v w) (f P - g P)
   let q31 : ℝ := Tropic.Op.sub Mist.kit q2 q6
   have q40 := fun (q37 : Tropic.Good Mist.kit false false q4) => have q38 := (And.left (@Iff.mp _ _ (@And.left _ _ (@Mist.powFacts q3 d)) q37) :);
     (@Iff.mp (0 < q3) (¬Tropic.Good Mist.kit true true q3) q21 (green_pos E w (m • P)) (Tropic.Step.of_zero Mist.kit q3 true q38) :)
   let q42 := Real.log q4
   let q43 := Real.log q11
   let q44 := Real.log q12
   let q45 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) q42) q44
   let q46 := Real.log q16
   let q47 : ℝ := Tropic.Op.sub Mist.kit q44 q46
   let q48 := Real.log q13
   let q49 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q42) q48
   let q50 : ℝ := Tropic.Op.sup Mist.kit q11 q12
   let q51 := Real.log q50
   let q52 : ℝ := Tropic.Op.sub Mist.kit q48 q51
   let q53 := Real.log q14
   let q54 : ℝ := Tropic.Op.sub Mist.kit q43 q53
   let q55 : (Tropic.Basis Mist.kit) := { base := 27, env := Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => q42) fun h =>
                                            Tropic.Op.add Mist.kit (Real.log q2) q42)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) q42) q43) fun h => q43)
                                            (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit (Real.log q6) q42))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => q45) (Tropic.fork Mist.kit 8 (fun h =>
                                            q44) fun h => Tropic.Op.sub Mist.kit q46 q43)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q46) fun h => q47) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit
                                            (Real.log q2) (Real.log q6)) fun h => Real.log q8)))) (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.add Mist.kit (Real.log q8) q42)
     (Tropic.fork Mist.kit 15 (fun h => q49) fun h => q48)) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit q46 q48) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q8)) (Tropic.fork Mist.kit 19
     (fun h => Tropic.Op.sub Mist.kit q51 q43) fun h => q51))) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 21 (fun h => q52) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q2)) fun h =>
     Tropic.Op.sub Mist.kit q51 q44)) (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => Tropic.Op.sub Mist.kit q53 q44) fun h => q53) (Tropic.fork Mist.kit 26 (fun h => q54) fun h => Tropic.Op.sub Mist.kit q53 q48)))) }
   have q56 := Tropic.spot_intro Mist.kit q55 6 (Tropic.Op.add Mist.kit (Real.log q6) q42) 27 rfl rfl
   have q57 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) q42) q44
   have q58 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q55 7 q45 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q55 8 q44 27 rfl rfl) _ _ q56 q57
   have q59 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q55 _ _ (@Tropic.spot_intro _ q55 13 _ 27 rfl rfl) q42 _ (@Tropic.spot_intro _ q55 1 q42 27 rfl rfl) _ _ (@Tropic.spot_intro _ q55 14 _ 27 rfl rfl) rfl)
   have q60 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q58) _ q59
   have q61 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 5 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 6 _ 27 rfl rfl) rfl) _ q60
   have q62 := Tropic.spot_intro Mist.kit q55 14 (Tropic.Op.add Mist.kit (Real.log q8) q42) 27 rfl rfl
   have q63 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q42) q48
   have q64 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q55 15 q49 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q55 16 q48 27 rfl rfl) _ _ q62 q63
   have q65 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q55 17 _ 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q55 16 q48 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q55 10 q46 27 rfl rfl) (Tropic.Op.subRow Mist.kit q46 q48)
   have q66 := Tropic.Lin.rzPlus _ _ _ q64 _ (Tropic.Lin.rzNeg _ _ _ q65)
   have q67 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q55 11 q47 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q55 10 q46 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q55 8 q44 27 rfl rfl) (Tropic.Op.subRow Mist.kit q44 q46)
   have q68 := Tropic.spot_intro Mist.kit q55 13 (Real.log q8) 27 rfl rfl
   have q69 := Tropic.spot_intro Mist.kit q55 5 (Real.log q6) 27 rfl rfl
   have q70 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q8)
   have q71 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q55 18 _ 27 rfl rfl) _ _ q68 _ _ q69 q70
   have q72 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q67) _ q71
   have q73 := Tropic.Lin.rzPlus _ _ _ q61 _ (Tropic.Lin.rzPlus _ _ _ q66 _ q72)
   have q83 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q55 _ _ (@Tropic.spot_intro _ q55 0 _ 27 rfl rfl) q42 _ (@Tropic.spot_intro _ q55 1 q42 27 rfl rfl) _ _ (@Tropic.spot_intro _ q55 2 _ 27 rfl rfl) rfl)
   have q84 := Tropic.spot_intro Mist.kit q55 3 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) q42) q43) 27 rfl rfl
   have q85 := Tropic.spot_intro Mist.kit q55 2 (Tropic.Op.add Mist.kit (Real.log q2) q42) 27 rfl rfl
   have q86 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) q42) q43
   have q87 := Tropic.Lin.radd _ _ _ _ q84 _ _ (Tropic.spot_intro Mist.kit q55 4 q43 27 rfl rfl) _ _ q85 q86
   have q88 := Tropic.Lin.radd _ _ _ _ q69 _ _ (Tropic.spot_intro Mist.kit q55 1 q42 27 rfl rfl) _ _ q56 rfl
   have q89 := Tropic.Lin.rzPlus _ _ _ q83 _ (Tropic.Lin.rzPlus _ _ _ q87 _ q88)
   have q90 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q55 9 _ 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q55 4 q43 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q55 10 q46 27 rfl rfl) (Tropic.Op.subRow Mist.kit q46 q43)
   have q91 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q58) _ (Tropic.Lin.rzNeg _ _ _ q90)
   have q92 := Tropic.spot_intro Mist.kit q55 0 (Real.log q2) 27 rfl rfl
   have q93 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q6)
   have q94 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q55 12 _ 27 rfl rfl) _ _ q69 _ _ q92 q93
   have q95 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q67) _ (Tropic.Lin.rzNeg _ _ _ q94)
   have q96 := Tropic.Lin.rzPlus _ _ _ q89 _ (Tropic.Lin.rzPlus _ _ _ q91 _ q95)
   have q100 := Tropic.Step.prod_sign Mist.kit q2 q4 q11 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q24
   let q113 : ℝ := Tropic.Op.sub Mist.kit q6 q8
   have q161 := fun (q15 : ¬Tropic.Good Mist.kit true true q17) => have q35 := (fun (q33 : Tropic.Good Mist.kit true true q6) => have q34 := (Tropic.Step.prod_sign Mist.kit q6 q4 q12 (@Eq.refl ℝ q12) true false q33 q24 :);
     (Mist.Rule.bridge_pn q12 q16 false q15 q26 q34 :) :); have q76 := (fun (q74 : Tropic.Good Mist.kit false false q6) => have q75 := (Tropic.Step.prod_sign Mist.kit q6 q4 q12 (@Eq.refl ℝ q12) true false
     (Tropic.Step.of_zero Mist.kit q6 true q74) q24 :); (Mist.Rule.bridge_pn q12 q16 false q15 q26 q75 :) :); have q77 := (Tropic.Step.prod_nz Mist.kit q6 q4 q12 rfl q76 q40 :); have q78 := (Tropic.Step.of_zero Mist.kit q45 false
     (Mist.Rule.log_mul _ _ _ rfl q77) :); have q79 := (Tropic.Lin.ofGood _ _ _ q47 _ _ _ (Tropic.spot_intro Mist.kit q55 7 q45 27 rfl rfl) q78 :); have q80 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q47 _ q73)
     (Tropic.Pack.spot (Nat.pow 27 7)) q79 :); have q130 := (fun (q41 : ¬Tropic.Good Mist.kit false false q11) => have q97 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) q42) q43) true
     (Mist.Rule.log_mul _ _ _ rfl q41) :); have q98 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q47 _ q96) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Lin.ofGood _ _ _ q47 _ _ _ q84 q97) :); have q101 := (fun
     (q99 : Tropic.Good Mist.kit true true q11) => q41 (Tropic.Step.sign_zero _ _ q100 q99) :); have q102 := (Mist.Rule.bridge_l q16 q11 false (Tropic.Op.maxX Mist.kit q11 q13) q101 :); have q103 := (Tropic.Lin.ofGood _ _ true q47 false _ _
     (@Tropic.spot_intro _ q55 9 _ 27 rfl rfl) q102 :); have q110 := (Mist.Rule.bridge_np q16 q11 false (Tropic.Op.maxX Mist.kit q11 q13) q101 :); have q112 := (fun (q82 : ¬q28 ≤ q29) => have q104 := (Tropic.Op.orElim _ _ (@And.left _ _
     (@And.right _ _ (@Mist.Ultra.sub _ _ _ _ _ qi1))) q82 :); have q105 := (@Iff.mp _ (Tropic.Good Mist.kit false false q31) (Tropic.Op.eqSub Mist.kit q2 q6) q104 :); have q106 := (Mist.Rule.bridge_l q2 q6 false
     (Tropic.Step.of_zero Mist.kit q31 false q105) q35 :); have q107 := (Tropic.Lin.ofGood _ _ true q47 false _ _ (@Tropic.spot_intro _ q55 12 _ 27 rfl rfl) q106 :); have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 27 9)) q103 (Tropic.Pack.spot (Nat.pow 27 12)) q107 :); have q109 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 7)) q79 _ q108 :); (Tropic.Lin.finish Mist.kit q55 true q47 true (Tropic.Pack.spot (Nat.pow 27 11))
     (Tropic.spot_intro Mist.kit q55 11 q47 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot
     (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot
     (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 0)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 12)))))
     (Tropic.Lin.plus _ _ _ _ _ q98 _ q109) 0 (@Tropic.checked _ q55 _ 27 rfl rfl) (Mist.Rule.bridge_s q12 q16 false q15 q110) :) :); have q114 := (@Iff.mp _ (Tropic.Good Mist.kit true true q113) (Tropic.Op.leSub Mist.kit q6 q8)
     (Classical.byContradiction q112) :); have q117 := (fun (q81 : Tropic.Good Mist.kit false false q8) => have q115 := (Mist.Rule.bridge_nn q6 q8 true q114 (Tropic.Step.of_zero Mist.kit q8 true q81) :);
     have q116 := (Tropic.Step.prod_sign Mist.kit q6 q4 q12 rfl true false q115 q24 :); (Mist.Rule.bridge_pn q12 q16 false q15 q26 q116 :) :); have q118 := (Tropic.Step.prod_nz Mist.kit q8 q4 q13 rfl q117 q40 :);
     have q119 := (Tropic.Step.of_zero Mist.kit q49 true (Mist.Rule.log_mul _ _ _ rfl q118) :); have q120 := (Tropic.Lin.ofGood _ _ _ q47 _ _ _ (Tropic.spot_intro Mist.kit q55 15 q49 27 rfl rfl) q119 :); have q123 := (fun
     (q121 : Tropic.Good Mist.kit true true q13) => Tropic.Step.prod_nz Mist.kit q8 q4 q13 rfl q117 q40 (Tropic.Step.sign_zero _ _ q25 q121) :); have q124 := (Mist.Rule.bridge_l q16 q13 false (Tropic.Op.maxY Mist.kit q11 q13) q123 :);
     have q125 := (Tropic.Lin.ofGood _ _ true q47 false _ _ (@Tropic.spot_intro _ q55 17 _ 27 rfl rfl) q124 :); have q126 := (Tropic.Lin.ofGood _ _ true q47 true _ _ (@Tropic.spot_intro _ q55 18 _ 27 rfl rfl)
     (Mist.Rule.bridge_lr q6 q8 false q114 q35) :); have q127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 17)) q125 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))) q126 :); have q128 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) q120 _ q127 :); (Tropic.Lin.finish Mist.kit q55 true q47 true (Tropic.Pack.spot (Nat.pow 27 11)) (@Tropic.spot_intro _ _ 11 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot
     (Nat.pow 27 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))))) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18)))))) (Tropic.Lin.plus _ _ _ _ _ q80 _ q128) 0 (@Tropic.checked _ q55 _ 27 rfl rfl)
     (Mist.Rule.bridge_s q12 q16 false q15 q110) :) :); have q132 := (fun (q36 : ¬Tropic.Good Mist.kit false false q2) => Tropic.Step.prod_nz Mist.kit q2 q4 q11 rfl q36 q40 (Classical.byContradiction q130) :);
     have q133 := (Tropic.Step.of_zero Mist.kit q2 true (Classical.byContradiction q132) :); have q135 := (fun (q27 : ¬q28 ≤ q29) => have q30 := (Tropic.Op.orElim _ _ (@And.left _ _ (@And.right _ _ (@Mist.Ultra.sub _ _ _ _ _ qi1))) q27 :);
     have q32 := (@Iff.mp _ (Tropic.Good Mist.kit false false q31) (Tropic.Op.eqSub Mist.kit q2 q6) q30 :); (Mist.Rule.bridge_np q2 q6 false (Tropic.Step.of_zero Mist.kit q31 false q32) q35 q133 :) :); have q136 := (@Iff.mp _
     (Tropic.Good Mist.kit true true q113) (Tropic.Op.leSub Mist.kit q6 q8) (Classical.byContradiction q135) :); have q139 := (fun (q19 : Tropic.Good Mist.kit false false q8) => have q137 := (Mist.Rule.bridge_nn q6 q8 true q136
     (Tropic.Step.of_zero Mist.kit q8 true q19) :); have q138 := (Tropic.Step.prod_sign Mist.kit q6 q4 q12 rfl true false q137 q24 :); (Mist.Rule.bridge_pn q12 q16 false q15 q26 q138 :) :); have q141 := (fun
     (q18 : Tropic.Good Mist.kit true true q13) => Tropic.Step.prod_nz Mist.kit q8 q4 q13 rfl q139 q40 (Tropic.Step.sign_zero _ _ q25 q18) :); have q142 := (Mist.Rule.bridge_np q16 q13 false (Tropic.Op.maxY Mist.kit q11 q13) q141 :);
     have q144 := (Tropic.Step.prod_nz Mist.kit q8 q4 q13 rfl q139 q40 :); have q145 := (Tropic.Step.of_zero Mist.kit q49 true (Mist.Rule.log_mul _ _ _ rfl q144) :); have q146 := (Tropic.Lin.ofGood _ _ _ q47 _ _ _
     (Tropic.spot_intro Mist.kit q55 15 q49 27 rfl rfl) q145 :); have q148 := (Tropic.Step.prod_sign Mist.kit q2 q4 q11 (@Eq.refl ℝ q11) true false q133 q24 :); have q151 := (fun (q147 : Tropic.Good Mist.kit false false
     (Tropic.Op.sub Mist.kit q16 q11)) => have q149 := (Mist.Rule.bridge_nn q16 q11 true (Tropic.Step.of_zero _ _ true q147) q148 :); (Mist.Rule.bridge_np q16 q13 false (Tropic.Op.maxY Mist.kit q11 q13) q141 q149 :) :);
     have q152 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q11 q13 q151) :); have q153 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q46 q48) false q152 :); have q154 := (Tropic.Lin.ofGood _ _ _ q47 _ _ _
     (@Tropic.spot_intro _ q55 17 _ 27 rfl rfl) q153 :); have q155 := (Tropic.Lin.ofGood _ _ true q47 true _ _ (@Tropic.spot_intro _ q55 18 _ 27 rfl rfl) (Mist.Rule.bridge_lr q6 q8 false q136 q35) :); have q156 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 27 17)) q154 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))) q155 :); have q157 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) q146 _ q156 :); have q159 := (fun
     (q143 : ¬Tropic.Good Mist.kit true true q47) => Tropic.Lin.finish Mist.kit q55 true q47 true (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.spot_intro Mist.kit q55 11 q47 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13))
     (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 16)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))))) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18)))))) (Tropic.Lin.plus _ _ _ _ _ q80 _ q157) 0 (@Tropic.checked _ q55 _ 27 rfl rfl) q143 :);
     (Mist.Rule.bridge_s q12 q16 false q15 q142 (Classical.byContradiction q159) :)
   have q162 := @Iff.mpr _ (Tropic.Good Mist.kit true true q17) (Tropic.Op.leSub Mist.kit q12 q16) (Classical.byContradiction q161)
   let q164 : ℝ := Tropic.Op.sub Mist.kit q13 q50
   let q168 := DFunLike.coe (World.v w) (f P)
   have q169 := Tropic.Step.prod_sign Mist.kit q6 q4 q12 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q24
   have q170 := Mist.Rule.bridge_nn q50 q12 false (Tropic.Op.maxY Mist.kit q11 q12) q169
   have q173 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q55 23 _ 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q55 8 q44 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q55 20 q51 27 rfl rfl) (Tropic.Op.subRow Mist.kit q51 q44)
   have q174 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q64) _ (Tropic.Lin.rzNeg _ _ _ q173)
   have q175 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q55 21 q52 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q55 20 q51 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q55 16 q48 27 rfl rfl) (Tropic.Op.subRow Mist.kit q48 q51)
   have q176 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q175) _ (Tropic.Lin.rzNeg _ _ _ q71)
   have q177 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q55 _ (@Tropic.Lin.rzNeg _ q55 _ q88) _ (@Tropic.Lin.rzPlus _ q55 _ q58 _ (@Tropic.Lin.radd _ q55 _ _ q68 q42 _ (Tropic.spot_intro Mist.kit q55 1 q42 27 rfl rfl) _ _ q62 rfl))) _
     (Tropic.Lin.rzPlus _ _ _ q174 _ q176)
   have q180 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q55 19 _ 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q55 4 q43 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q55 20 q51 27 rfl rfl) (Tropic.Op.subRow Mist.kit q51 q43)
   have q181 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q64) _ (Tropic.Lin.rzNeg _ _ _ q180)
   have q182 := Tropic.Op.subRow Mist.kit (Real.log q8) (Real.log q2)
   have q183 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q55 22 _ 27 rfl rfl) _ _ q92 _ _ q68 q182
   have q184 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q175) _ q183
   have q185 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q55 _ q83 _ (@Tropic.Lin.rzPlus _ q55 _ q87 _ (@Tropic.Lin.radd _ q55 _ _ q68 q42 _ (Tropic.spot_intro Mist.kit q55 1 q42 27 rfl rfl) _ _ q62 rfl))) _
     (Tropic.Lin.rzPlus _ _ _ q181 _ q184)
   let q201 : ℝ := Tropic.Op.sub Mist.kit q8 q2
   have q222 := Tropic.spot_intro Mist.kit q55 18 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q8)) 27 rfl rfl
   have q260 := fun (q163 : ¬Tropic.Good Mist.kit true true q164) => have q190 := (fun (q188 : Tropic.Good Mist.kit false false q8) => have q189 := (Tropic.Step.prod_sign Mist.kit q8 q4 q13 (@Eq.refl ℝ q13) true false
     (Tropic.Step.of_zero Mist.kit q8 true q188) q24 :); (Mist.Rule.bridge_pn q13 q50 false q163 q170 q189 :) :); have q191 := (Tropic.Step.prod_nz Mist.kit q8 q4 q13 rfl q190 q40 :); have q192 := (Tropic.Step.of_zero Mist.kit q49 false
     (Mist.Rule.log_mul _ _ _ rfl q191) :); have q193 := (Tropic.Lin.ofGood _ _ _ q52 _ _ _ (Tropic.spot_intro Mist.kit q55 15 q49 27 rfl rfl) q192 :); have q200 := (fun (q198 : Tropic.Good Mist.kit true true q8) =>
     have q199 := (Tropic.Step.prod_sign Mist.kit q8 q4 q13 (@Eq.refl ℝ q13) true false q198 q24 :); (Mist.Rule.bridge_pn q13 q50 false q163 q170 q199 :) :); have q227 := (fun (q172 : ¬Tropic.Good Mist.kit false false q11) =>
     have q186 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) q42) q43) true (Mist.Rule.log_mul _ _ _ rfl q172) :); have q187 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q52 _ q185) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Lin.ofGood _ _ _ q52 _ _ _ q84 q186) :); have q195 := (fun (q194 : Tropic.Good Mist.kit true true q11) => q172
     (Tropic.Step.sign_zero _ _ q100 q194) :); have q196 := (Mist.Rule.bridge_l q50 q11 false (Tropic.Op.maxX Mist.kit q11 q12) q195 :); have q197 := (Tropic.Lin.ofGood _ _ true q52 false _ _
     (@Tropic.spot_intro _ q55 19 _ 27 rfl rfl) q196 :); have q206 := (Mist.Rule.bridge_np q50 q11 false (Tropic.Op.maxX Mist.kit q11 q12) q195 :); have q208 := (fun (q179 : q29 ≤ q168) => have q202 := (@Iff.mp _
     (Tropic.Good Mist.kit true true q201) (Tropic.Op.leSub Mist.kit q8 q2) q179 :); have q203 := (Tropic.Lin.ofGood _ _ true q52 true _ _ (@Tropic.spot_intro _ q55 22 _ 27 rfl rfl) (Mist.Rule.bridge_lr q8 q2 false q202 q200) :);
     have q204 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 19)) q197 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 22))) q203 :); have q205 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 15)) q193 _ q204 :);
     (Tropic.Lin.finish Mist.kit q55 true q52 true (Tropic.Pack.spot (Nat.pow 27 21)) (Tropic.spot_intro Mist.kit q55 21 q52 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 14)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 19)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20)))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 21)) (Tropic.Pack.spot (Nat.pow 27 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 22)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 22)))))) (Tropic.Lin.plus _ _ _ _ _ q187 _ q205) 0 (@Tropic.checked _ q55 _ 27 rfl rfl) (Mist.Rule.bridge_s q13 q50 false q163 q206) :) :);
     have q209 := (Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.sub _ _ _ _ _ qi1)) q208 :); have q210 := (@Iff.mp _ (Tropic.Good Mist.kit false false q113) (Tropic.Op.eqSub Mist.kit q6 q8) q209 :); have q212 := (fun
     (q178 : Tropic.Good Mist.kit false false q6) => Mist.Rule.bridge_np q6 q8 false (Tropic.Step.of_zero Mist.kit q113 false q210) q200 (Tropic.Step.of_zero Mist.kit q6 true q178) :);
     have q213 := (Tropic.Step.prod_nz Mist.kit q6 q4 q12 rfl q212 q40 :); have q214 := (Tropic.Step.of_zero Mist.kit q45 true (Mist.Rule.log_mul _ _ _ rfl q213) :); have q215 := (Tropic.Lin.ofGood _ _ _ q52 _ _ _
     (Tropic.spot_intro Mist.kit q55 7 q45 27 rfl rfl) q214 :); have q216 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q52 _ q177) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q215 :); have q219 := (fun
     (q217 : Tropic.Good Mist.kit true true q12) => Tropic.Step.prod_nz Mist.kit q6 q4 q12 rfl q212 q40 (Tropic.Step.sign_zero _ _ q169 q217) :); have q220 := (Mist.Rule.bridge_l q50 q12 false (Tropic.Op.maxY Mist.kit q11 q12) q219 :);
     have q221 := (Tropic.Lin.ofGood _ _ true q52 false _ _ (@Tropic.spot_intro _ q55 23 _ 27 rfl rfl) q220 :); have q223 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q8)) false
     (Mist.Rule.bridge_eq _ _ q210) :); have q224 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 23)) q221 (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.Lin.ofGood _ _ _ q52 _ _ _ q222 q223) :); have q225 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 27 15)) q193 _ q224 :); (Tropic.Lin.finish Mist.kit q55 true q52 true (Tropic.Pack.spot (Nat.pow 27 21)) (Tropic.spot_intro Mist.kit q55 21 q52 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13))
     (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot
     (Nat.pow 27 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 23)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 20)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 21)) (Tropic.Pack.spot (Nat.pow 27 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 23)) (Tropic.Pack.spot (Nat.pow 27 18))))) (Tropic.Lin.plus _ _ _ _ _ q216 _ q225) 0
     (@Tropic.checked _ q55 _ 27 rfl rfl) (Mist.Rule.bridge_s q13 q50 false q163 q206) :) :); have q229 := (fun (q171 : ¬Tropic.Good Mist.kit false false q2) => Tropic.Step.prod_nz Mist.kit q2 q4 q11 rfl q171 q40
     (Classical.byContradiction q227) :); have q230 := (Tropic.Step.of_zero Mist.kit q2 true (Classical.byContradiction q229) :); have q233 := (fun (q167 : q29 ≤ q168) => have q231 := (@Iff.mp _ (Tropic.Good Mist.kit true true q201)
     (Tropic.Op.leSub Mist.kit q8 q2) q167 :); have q232 := (Tropic.Step.prod_sign Mist.kit q8 q4 q13 rfl true false (Mist.Rule.bridge_nn q8 q2 true q231 q230) q24 :); (Mist.Rule.bridge_pn q13 q50 false q163 q170 q232 :) :);
     have q234 := (Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.sub _ _ _ _ _ qi1)) q233 :); have q235 := (@Iff.mp _ (Tropic.Good Mist.kit false false q113) (Tropic.Op.eqSub Mist.kit q6 q8) q234 :); have q237 := (fun
     (q166 : Tropic.Good Mist.kit false false q6) => Mist.Rule.bridge_np q6 q8 false (Tropic.Step.of_zero Mist.kit q113 false q235) q200 (Tropic.Step.of_zero Mist.kit q6 true q166) :); have q239 := (fun
     (q165 : Tropic.Good Mist.kit true true q12) => Tropic.Step.prod_nz Mist.kit q6 q4 q12 rfl q237 q40 (Tropic.Step.sign_zero _ _ q169 q165) :); have q240 := (Mist.Rule.bridge_np q50 q12 false (Tropic.Op.maxY Mist.kit q11 q12) q239 :);
     have q242 := (Tropic.Step.prod_nz Mist.kit q6 q4 q12 rfl q237 q40 :); have q243 := (Tropic.Step.of_zero Mist.kit q45 true (Mist.Rule.log_mul _ _ _ rfl q242) :); have q244 := (Tropic.Lin.ofGood _ _ _ q52 _ _ _
     (Tropic.spot_intro Mist.kit q55 7 q45 27 rfl rfl) q243 :); have q245 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q52 _ q177) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q244 :);
     have q247 := (Tropic.Step.prod_sign Mist.kit q2 q4 q11 (@Eq.refl ℝ q11) true false q230 q24 :); have q250 := (fun (q246 : Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q50 q11)) =>
     have q248 := (Mist.Rule.bridge_nn q50 q11 true (Tropic.Step.of_zero _ _ true q246) q247 :); (Mist.Rule.bridge_np q50 q12 false (Tropic.Op.maxY Mist.kit q11 q12) q239 q248 :) :); have q251 := (Mist.Rule.bridge_eq _ _
     (Tropic.Op.maxComp Mist.kit q11 q12 q250) :); have q252 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q51 q44) false q251 :); have q253 := (Tropic.Lin.ofGood _ _ _ q52 _ _ _
     (@Tropic.spot_intro _ q55 23 _ 27 rfl rfl) q252 :); have q254 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q8)) false (Mist.Rule.bridge_eq _ _ q235) :); have q255 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 27 23)) q253 (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.Lin.ofGood _ _ _ q52 _ _ _ q222 q254) :); have q256 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 15)) q193 _ q255 :); have q258 := (fun
     (q241 : ¬Tropic.Good Mist.kit true true q52) => Tropic.Lin.finish Mist.kit q55 true q52 true (Tropic.Pack.spot (Nat.pow 27 21)) (Tropic.spot_intro Mist.kit q55 21 q52 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot
     (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 16)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 23)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 20)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 21)) (Tropic.Pack.spot (Nat.pow 27 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 23)) (Tropic.Pack.spot (Nat.pow 27 18))))) (Tropic.Lin.plus _ _ _ _ _ q245 _ q256) 0
     (@Tropic.checked _ q55 _ 27 rfl rfl) q241 :); (Mist.Rule.bridge_s q13 q50 false q163 q240 (Classical.byContradiction q258) :)
   have q261 := @Iff.mpr _ (Tropic.Good Mist.kit true true q164) (Tropic.Op.leSub Mist.kit q13 q50) (Classical.byContradiction q260)
   have q267 := Mist.Rule.bridge_nn q14 q13 false (Tropic.Op.maxY Mist.kit q12 q13) q25
   have q272 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q55 24 _ 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q55 8 q44 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q55 25 q53 27 rfl rfl) (Tropic.Op.subRow Mist.kit q53 q44)
   have q273 := Tropic.Lin.rzPlus _ _ _ q58 _ (Tropic.Lin.rzNeg _ _ _ q272)
   have q274 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q55 26 q54 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q55 25 q53 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q55 4 q43 27 rfl rfl) (Tropic.Op.subRow Mist.kit q43 q53)
   have q275 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q274) _ q94
   have q276 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q55 _ (@Tropic.Lin.radd _ q55 _ _ q92 q42 _ (Tropic.spot_intro Mist.kit q55 1 q42 27 rfl rfl) _ _ q85 rfl) _ (@Tropic.Lin.rzPlus _ q55 _ (@Tropic.Lin.rzNeg _ q55 _ q87) _
     (@Tropic.Lin.rzNeg _ q55 _ q88))) _ (Tropic.Lin.rzPlus _ _ _ q273 _ q275)
   have q304 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q55 27 _ 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q55 16 q48 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q55 25 q53 27 rfl rfl) (Tropic.Op.subRow Mist.kit q53 q48)
   have q305 := Tropic.Lin.rzPlus _ _ _ q64 _ (Tropic.Lin.rzNeg _ _ _ q304)
   have q306 := Tropic.Lin.rzPlus _ _ _ q305 _ (@Tropic.Lin.rzPlus _ q55 _ (Tropic.Lin.rzNeg _ _ _ q274) _ (@Tropic.Lin.rzNeg _ q55 _ q183))
   have q307 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q55 _ (@Tropic.Lin.radd _ q55 _ _ q92 q42 _ (Tropic.spot_intro Mist.kit q55 1 q42 27 rfl rfl) _ _ q85 rfl) _ (@Tropic.Lin.rzPlus _ q55 _
     (@Tropic.Lin.rzNeg _ q55 _ q87) _ q59)) _ q306
   have q314 := Tropic.spot_intro Mist.kit q55 22 (Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q2)) 27 rfl rfl
   have q354 := fun (q1 : ¬(q5 ≤ max q7 q9 ∧ q7 ≤ max q5 q9 ∧ q9 ≤ max q5 q7)) => have q263 := (fun (q10 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q14)) => have q262 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
     (Tropic.Op.sub Mist.kit q11 q14)) (Tropic.Op.leSub Mist.kit q11 q14) q10 :); (q1 (And.intro q262 (And.intro q162 q261)) :) :); have q279 := (fun (q277 : Tropic.Good Mist.kit false false q2) =>
     have q278 := (Tropic.Step.prod_sign Mist.kit q2 q4 q11 (@Eq.refl ℝ q11) true false (Tropic.Step.of_zero Mist.kit q2 true q277) q24 :); (Mist.Rule.bridge_pn q11 q14 false q263 q267 q278 :) :);
     have q280 := (Tropic.Step.prod_nz Mist.kit q2 q4 q11 rfl q279 q40 :); have q281 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) q42) q43) false (Mist.Rule.log_mul _ _ _ rfl q280) :);
     have q282 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q54 _ q276) (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Lin.ofGood _ _ _ q54 _ _ _ q84 q281) :); have q291 := (fun (q289 : Tropic.Good Mist.kit true true q2) =>
     have q290 := (Tropic.Step.prod_sign Mist.kit q2 q4 q11 (@Eq.refl ℝ q11) true false q289 q24 :); (Mist.Rule.bridge_pn q11 q14 false q263 q267 q290 :) :); have q308 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q54 _ q307)
     (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Lin.ofGood _ _ _ q54 _ _ _ q84 q281) :); have q322 := (fun (q269 : ¬Tropic.Good Mist.kit false false q12) => have q283 := (Tropic.Step.of_zero Mist.kit q45 true
     (Mist.Rule.log_mul _ _ _ rfl q269) :); have q284 := (Tropic.Lin.ofGood _ _ _ q54 _ _ _ (Tropic.spot_intro Mist.kit q55 7 q45 27 rfl rfl) q283 :); have q286 := (fun (q285 : Tropic.Good Mist.kit true true q12) => q269
     (Tropic.Step.sign_zero _ _ q169 q285) :); have q287 := (Mist.Rule.bridge_l q14 q12 false (Tropic.Op.maxX Mist.kit q12 q13) q286 :); have q288 := (Tropic.Lin.ofGood _ _ true q54 false _ _
     (@Tropic.spot_intro _ q55 24 _ 27 rfl rfl) q287 :); have q296 := (Mist.Rule.bridge_np q14 q12 false (Tropic.Op.maxX Mist.kit q12 q13) q286 :); have q298 := (fun (q271 : q168 ≤ q28) => have q292 := (@Iff.mp _
     (Tropic.Good Mist.kit true true q31) (Tropic.Op.leSub Mist.kit q2 q6) q271 :); have q293 := (Tropic.Lin.ofGood _ _ true q54 true _ _ (@Tropic.spot_intro _ q55 12 _ 27 rfl rfl) (Mist.Rule.bridge_lr q2 q6 false q292 q291) :);
     have q294 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 24)) q288 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) q293 :); have q295 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 7))) q284 _ q294 :); (Tropic.Lin.finish Mist.kit q55 true q54 true (Tropic.Pack.spot (Nat.pow 27 26)) (Tropic.spot_intro Mist.kit q55 26 q54 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5))
     (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 24)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 26)) (Tropic.Pack.spot (Nat.pow 27 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))))) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))))) (Tropic.Lin.plus _ _ _ _ _ q282 _ q295) 0 (@Tropic.checked _ q55 _ 27 rfl rfl)
     (Mist.Rule.bridge_s q11 q14 false q263 q296) :) :); have q299 := (Tropic.Op.orElim _ _ (@And.right _ _ (@And.right _ _ (@Mist.Ultra.sub _ _ _ _ _ qi1))) q298 :); have q300 := (@Iff.mp _ (Tropic.Good Mist.kit false false q201)
     (Tropic.Op.eqSub Mist.kit q8 q2) q299 :); have q302 := (fun (q270 : Tropic.Good Mist.kit false false q8) => Mist.Rule.bridge_np q8 q2 false (Tropic.Step.of_zero Mist.kit q201 false q300) q291
     (Tropic.Step.of_zero Mist.kit q8 true q270) :); have q309 := (Tropic.Step.prod_nz Mist.kit q8 q4 q13 rfl q302 q40 :); have q310 := (Tropic.Step.of_zero Mist.kit q49 true (Mist.Rule.log_mul _ _ _ rfl q309) :);
     have q311 := (Tropic.Lin.ofGood _ _ _ q54 _ _ _ (Tropic.spot_intro Mist.kit q55 15 q49 27 rfl rfl) q310 :); have q315 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q2)) false
     (Mist.Rule.bridge_eq _ _ q300) :); have q319 := (fun (q303 : ¬Tropic.Good Mist.kit true true q13) => have q312 := (Mist.Rule.bridge_l q14 q13 false (Tropic.Op.maxY Mist.kit q12 q13) q303 :);
     have q313 := (Tropic.Lin.ofGood _ _ true q54 false _ _ (@Tropic.spot_intro _ q55 27 _ 27 rfl rfl) q312 :); have q316 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 27)) q313 (Tropic.Pack.spot (Nat.pow 27 22))
     (Tropic.Lin.ofGood _ _ _ q54 _ _ _ q314 q315) :); have q317 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) q311 _ q316 :); (Tropic.Lin.finish Mist.kit q55 true q54 true (Tropic.Pack.spot
     (Nat.pow 27 26)) (Tropic.spot_intro Mist.kit q55 26 q54 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot
     (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14)))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 27)) (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 26)) (Tropic.Pack.spot (Nat.pow 27 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 22)) (Tropic.Pack.spot (Nat.pow 27 0)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13)))))))) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 27))
     (Tropic.Pack.spot (Nat.pow 27 22))))) (Tropic.Lin.plus _ _ _ _ _ q308 _ q317) 0 (@Tropic.checked _ q55 _ 27 rfl rfl) (Mist.Rule.bridge_s q11 q14 false q263 q296) :) :); have q320 := (Tropic.Step.sign_zero _ _ q25
     (Classical.byContradiction q319) :); (Tropic.Step.prod_nz Mist.kit q8 q4 q13 rfl q302 q40 q320 :) :); have q324 := (fun (q268 : ¬Tropic.Good Mist.kit false false q6) => Tropic.Step.prod_nz Mist.kit q6 q4 q12 rfl q268 q40
     (Classical.byContradiction q322) :); have q325 := (Tropic.Step.of_zero Mist.kit q6 true (Classical.byContradiction q324) :); have q328 := (fun (q266 : q168 ≤ q28) => have q326 := (@Iff.mp _ (Tropic.Good Mist.kit true true q31)
     (Tropic.Op.leSub Mist.kit q2 q6) q266 :); have q327 := (Tropic.Step.prod_sign Mist.kit q2 q4 q11 rfl true false (Mist.Rule.bridge_nn q2 q6 true q326 q325) q24 :); (Mist.Rule.bridge_pn q11 q14 false q263 q267 q327 :) :);
     have q329 := (Tropic.Op.orElim _ _ (@And.right _ _ (@And.right _ _ (@Mist.Ultra.sub _ _ _ _ _ qi1))) q328 :); have q330 := (@Iff.mp _ (Tropic.Good Mist.kit false false q201) (Tropic.Op.eqSub Mist.kit q8 q2) q329 :); have q332 := (fun
     (q265 : Tropic.Good Mist.kit false false q8) => Mist.Rule.bridge_np q8 q2 false (Tropic.Step.of_zero Mist.kit q201 false q330) q291 (Tropic.Step.of_zero Mist.kit q8 true q265) :); have q334 := (fun
     (q264 : Tropic.Good Mist.kit true true q13) => Tropic.Step.prod_nz Mist.kit q8 q4 q13 rfl q332 q40 (Tropic.Step.sign_zero _ _ q25 q264) :); have q335 := (Mist.Rule.bridge_np q14 q13 false (Tropic.Op.maxY Mist.kit q12 q13) q334 :);
     have q337 := (Tropic.Step.prod_nz Mist.kit q8 q4 q13 rfl q332 q40 :); have q338 := (Tropic.Step.of_zero Mist.kit q49 true (Mist.Rule.log_mul _ _ _ rfl q337) :); have q339 := (Tropic.Lin.ofGood _ _ _ q54 _ _ _
     (Tropic.spot_intro Mist.kit q55 15 q49 27 rfl rfl) q338 :); have q341 := (Tropic.Step.prod_sign Mist.kit q6 q4 q12 (@Eq.refl ℝ q12) true false q325 q24 :); have q344 := (fun (q340 : Tropic.Good Mist.kit false false
     (Tropic.Op.sub Mist.kit q14 q12)) => have q342 := (Mist.Rule.bridge_nn q14 q12 true (Tropic.Step.of_zero _ _ true q340) q341 :); (Mist.Rule.bridge_np q14 q13 false (Tropic.Op.maxY Mist.kit q12 q13) q334 q342 :) :);
     have q345 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q12 q13 q344) :); have q346 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q53 q48) false q345 :); have q347 := (Tropic.Lin.ofGood _ _ _ q54 _ _ _
     (@Tropic.spot_intro _ q55 27 _ 27 rfl rfl) q346 :); have q348 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q2)) false (Mist.Rule.bridge_eq _ _ q330) :); have q349 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 27 27)) q347 (Tropic.Pack.spot (Nat.pow 27 22)) (Tropic.Lin.ofGood _ _ _ q54 _ _ _ q314 q348) :); have q350 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) q339 _ q349 :);
     have q352 := (fun (q336 : ¬Tropic.Good Mist.kit true true q54) => Tropic.Lin.finish Mist.kit q55 true q54 true (Tropic.Pack.spot (Nat.pow 27 26)) (Tropic.spot_intro Mist.kit q55 26 q54 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot
     (Nat.pow 27 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 27)) (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 25)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 26)) (Tropic.Pack.spot (Nat.pow 27 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 22)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13)))))))) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 27)) (Tropic.Pack.spot (Nat.pow 27 22))))) (Tropic.Lin.plus _ _ _ _ _ q308 _ q350) 0 (@Tropic.checked _ q55 _ 27 rfl rfl) q336 :);
     (Mist.Rule.bridge_s q11 q14 false q263 q335 (Classical.byContradiction q352) :)
   exact Classical.byContradiction q354)

end OAI.NumberTheory.ShaFiniteness
