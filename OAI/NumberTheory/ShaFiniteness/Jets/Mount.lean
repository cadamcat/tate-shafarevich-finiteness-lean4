-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Jets.Wheel
public import OAI.NumberTheory.ShaFiniteness.Jets.TransferTrack

/-!
# Plugging scalar matrices into a workshop
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Jets
open OAI.NumberTheory.RankCircuits NSA Pas Growth

variable (D : Script) {A : Obj.{0}} [HIdx A]

def mount (p : HP D.S A) : HMatrix A A D.K →+* D.R :=
  (Op.inflateHom p).comp Op.ofMatrixHom

variable {D} {p : HP D.S A} {X : HMatrix A A D.K}
    {q : Nat.Primes} {v : FinEmb D.K q}

lemma mount_apply : mount D p X = Op.inflate p (Op.ofMatrix X) := rfl

lemma mount_coeff {i j g} (h : (mount D p X).coeff i j g ≠ 0) :
    (mount D p X).coeff i j g = X (p i) (p j) := by
  rw [mount_apply, Op.coeff_inflate, Op.coeff_ofMatrix] at h ⊢
  split_ifs <;> simp_all

lemma mount_pure : (mount D p X).Pure := by
  simp [mount_apply, Op.pure_ofMatrix]

lemma mount_local (h : (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) D.K) (fun ρ => LocalMat v (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix (delta% ρ.2)
  (delta% ρ.2) D.K) (HMatrix A A D.K) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) X))) :
    (mount D p X).Local v := by
  refine ⟨mount_pure.supp, Op.integralAt_iff.mpr (fun i j g => ?_)⟩
  by_cases hz : (mount D p X).coeff i j g = 0
  · rw [hz]; (suffices qqq0 : ‖DFunLike.coe v 0‖ ≤ 1 from (by
                 set_option backward.isDefEq.respectTransparency false in
                 have qq1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                 have qq2 := Transfer.Prog.models_push _ (fun ρ => D.K) (fixed D.K) _ 0 _ (fun i => 0) qq1 (@Transfer.tr_std ShelfModel.Stage.first D.K 0)
                 have qq3 := Transfer.Prog.rep_read _ _ _ _ _ (@Op.vn._proof_1 D.K D.field q v 0) _ qq2
                 have qq4 := primeFact q
                 have qq5 := FinEmb._proof_1 q
                 have qq6 := FinEmb._proof_2 q
                 have qq7 := FinEmb._proof_3 q
                 have qq8 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Op.vn v 0) _ (fun i => ‖DFunLike.coe v 0‖) qq1 qq3
                 have qq9 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) qq8 (@Transfer.tr_std ShelfModel.Stage.first ℝ 1)
                 have qq10 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq9
                 exact Transfer.finish _ _ qq10 (fun (qq11 : ShelfModel.Sample) => qqq0))); simp
  rw [mount_coeff hz]
  (suffices qqq0 : ∀ {A : Type} {X : Matrix A A D.K}, LocalMat v X → ∀ (capture : Type) {p : Port capture A} (i j : capture), ‖DFunLike.coe v (X (p.get i) (p.get j))‖ ≤ 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let qq4 := GermKit.U.standard Type
      let qq11 := HMatrix A A D.K
      let qq31 := ieval (hpGet p) i
      let qq32 := HMatrix.entry X qq31 (ieval (hpGet p) j)
      have qq33 := @HMatrix.entry._proof_1 A A D.K X qq31 (ieval (hpGet p) j)
      let qq45 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 D.K) qq11 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) qq4 Transfer.Prog.empty A) A) X
      have qq52 := primeFact q
      have qq53 := FinEmb._proof_1 q
      have qq54 := FinEmb._proof_2 q
      have qq55 := FinEmb._proof_3 q
      have qq74 := fun (qq1 : ShelfModel.Stage) => have qq72 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 A qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ A _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :);
        have qq6 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ A _ qq2 qq5 qq3 :); have qq7 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 D.K) _ _ qq6 :); have qq71 := (fun (qq8 : Reidx qq1)
        (qq9 : (i : ShelfModel.Sample) → Matrix (qq2 (qq8.run i)) (qq2 (qq8.run i)) D.K) (qq10 : Rep qq8.stage X qq9) => have qq12 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ A _ (fun i => qq2 (qq8.run i))
        (@Transfer.Prog.models_empty qq8.stage) (Rep.reidx qq3 qq8) :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 D.K) qq11 _ X _ qq9 qq12 qq10 :); have qq14 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        LocalMat v ρ.2) _ _ qq13 :); have qq70 := (fun (qq15 : Reidx qq8.stage) (qq16 : ∀ (i : ShelfModel.Sample), LocalMat v (qq9 (qq15.run i))) => have qq68 := (fun (qq17 : ShelfModel.Sample → Type) (qq18 : Rep qq15.stage D.S qq17) =>
        have qq19 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ D.S _ qq17 (@Transfer.Prog.models_empty qq15.stage) qq18 :); have qq20 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ A _ (fun i => qq2 (qq8.run
        (qq15.run i))) qq19 (Rep.reidx (Rep.reidx qq3 qq8) qq15) :); have qq21 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ qq20 :); have qq67 := (fun (qq22 : Reidx qq15.stage) (qq23 : (i : ShelfModel.Sample) → Port (qq17
        (qq22.run i)) (qq2 (qq8.run (qq15.run (qq22.run i))))) (qq24 : Rep qq22.stage p qq23) => have qq65 := (fun (qq25 : Reidx qq22.stage) (qq26 : (i : ShelfModel.Sample) → qq17 (qq22.run (qq25.run i))) (qq27 : Rep qq25.stage i qq26) =>
        have qq63 := (fun (qq28 : Reidx qq25.stage) (qq29 : (i : ShelfModel.Sample) → qq17 (qq22.run (qq25.run (qq28.run i)))) (qq30 : Rep qq28.stage j qq29) => have qq34 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ A _ (fun i =>
        qq2 (qq8.run (qq15.run (qq22.run (qq25.run (qq28.run i)))))) (@Transfer.Prog.models_empty qq28.stage) (@Rep.reidx _ qq4 _ A _ (@Rep.reidx _ qq4 _ A _ (@Rep.reidx _ qq4 _ A _ (Rep.reidx (Rep.reidx qq3 qq8) qq15) qq22) qq25) qq28) :);
        have qq35 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ A _ (fun i => qq2 (qq8.run (qq15.run (qq22.run (qq25.run (qq28.run i)))))) qq34 (@Rep.reidx _ qq4 _ A _ (@Rep.reidx _ qq4 _ A _ (@Rep.reidx _ qq4 _ A _ (Rep.reidx
        (Rep.reidx qq3 qq8) qq15) qq22) qq25) qq28) :); have qq36 := (Rep.reidx (@Rep.reidx _ qq11 _ X _ (@Rep.reidx _ qq11 _ X _ (@Rep.reidx _ qq11 _ X qq9 qq10 qq15) qq22) qq25) qq28 :); have qq37 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 D.K) qq11 _ X _ (fun i => qq9 (qq15.run (qq22.run (qq25.run (qq28.run i))))) qq35 qq36 :); have qq38 := (Rep.reidx (Rep.reidx (Rep.reidx qq18 qq22) qq25) qq28 :); have qq39 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) qq4 _ D.S _ (fun i => qq17 (qq22.run (qq25.run (qq28.run i)))) (@Transfer.Prog.models_empty qq28.stage) qq38 :); have qq40 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ A _ (fun i => qq2 (qq8.run (qq15.run (qq22.run
        (qq25.run (qq28.run i)))))) qq39 (@Rep.reidx _ qq4 _ A _ (@Rep.reidx _ qq4 _ A _ (@Rep.reidx _ qq4 _ A _ (Rep.reidx (Rep.reidx qq3 qq8) qq15) qq22) qq25) qq28) :); have qq41 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hpGet._proof_1 D.S A p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ qq40 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p qq23 qq24 qq25) qq28)) :); have qq42 := (@Transfer.Prog.models_push qq28.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr D.S A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq4 Transfer.Prog.empty D.S) A) (hpGet p)
        (fun i => ⟨⟨PUnit.unit, qq17 (qq22.run (qq25.run (qq28.run i)))⟩, qq2 (qq8.run (qq15.run (qq22.run (qq25.run (qq28.run i)))))⟩) (fun i => (qq23 (qq25.run (qq28.run i))).get) qq40 qq41 :); have qq43 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) D.S _ i _ (fun i => qq26 (qq28.run i)) qq42 (Rep.reidx qq27 qq28) :); have qq44 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S A (hpGet p) i) _ qq43 :);
        have qq46 := (@Transfer.Prog.models_push qq28.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 D.K) (fun ρ => ρ.1.1.2) A qq45 qq31 (fun i => ⟨⟨⟨PUnit.unit, qq2 (qq8.run (qq15.run (qq22.run (qq25.run
        (qq28.run i)))))⟩, qq2 (qq8.run (qq15.run (qq22.run (qq25.run (qq28.run i)))))⟩, qq9 (qq15.run (qq22.run (qq25.run (qq28.run i))))⟩) (fun i => (qq23 (qq25.run (qq28.run i))).get (qq26 (qq28.run i))) qq37 qq44 :);
        have qq47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D.S _ j _ qq29 qq42 qq30 :); have qq48 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S A (hpGet p) j) _ qq47 :);
        have qq49 := (@Transfer.Prog.models_push qq28.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 D.K) × ρ.1.1.2) (fun ρ => ρ.1.1.2) A (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 D.K) (fun ρ => ρ.1.1.2) A qq45 qq31) (ieval (hpGet p) j) (fun i => ⟨⟨⟨⟨PUnit.unit, qq2 (qq8.run (qq15.run (qq22.run (qq25.run (qq28.run i)))))⟩, qq2 (qq8.run (qq15.run
        (qq22.run (qq25.run (qq28.run i)))))⟩, qq9 (qq15.run (qq22.run (qq25.run (qq28.run i))))⟩, (qq23 (qq25.run (qq28.run i))).get (qq26 (qq28.run i))⟩) (fun i => (qq23 (qq25.run (qq28.run i))).get (qq29 i)) qq46 qq48 :);
        have qq50 := (Transfer.Prog.models_push _ (fun ρ => D.K) (fixed D.K) _ qq32 _ (fun i => qq9 (qq15.run (qq22.run (qq25.run (qq28.run i)))) ((qq23 (qq25.run (qq28.run i))).get (qq26 (qq28.run i))) ((qq23 (qq25.run (qq28.run i))).get
        (qq29 i))) (@Transfer.Prog.models_empty qq28.stage) (Transfer.Prog.rep_read _ _ _ _ _ qq33 _ qq49) :); have qq51 := (Transfer.Prog.rep_read _ _ _ _ _ (@Op.vn._proof_1 D.K D.field q v qq32) _ qq50 :);
        have qq56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Op.vn v qq32) _ (fun i => ‖DFunLike.coe v (qq9 (qq15.run (qq22.run (qq25.run (qq28.run i)))) ((qq23 (qq25.run (qq28.run i))).get (qq26 (qq28.run i))) ((qq23
        (qq25.run (qq28.run i))).get (qq29 i)))‖) (@Transfer.Prog.models_empty qq28.stage) qq51 :); have qq57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) qq56 (@Transfer.tr_std qq28.stage ℝ 1) :);
        have qq58 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq57 :); have qq61 := (fun (qq59 : ShelfModel.Sample) => @qqq0 _ _ (qq16 (qq22.run (qq25.run (qq28.run qq59)))) (qq17 (qq22.run (qq25.run (qq28.run qq59)))) (qq23
        (qq25.run (qq28.run qq59))) (qq26 (qq28.run qq59)) (qq29 qq59) :); (Transfer.doneBase qq28.stage _ (Transfer.finish _ _ qq58 qq61) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx qq18 qq22) qq25) qq63 :) :);
        (Transfer.discharge _ _ _ _ _ (Rep.reidx qq18 qq22) qq65 :) :); (Transfer.discharge _ _ (HP D.S A) _ _ qq21 qq67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq15.stage (Type 1) Type) qq68 :) :);
        (Transfer.dischargeProof _ _ _ h _ qq14 qq70 :) :); (Transfer.discharge _ _ qq11 _ _ qq7 qq71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq72 :)
      exact Transfer.doneClose _ _ qq74); rename_i qqc0; clear A qqc0 p X mount_local h i j hz; intro A X h capture p i j)
  exact h ..

lemma mount_comm_gate (g : Gate) : Commute (mount D p X) (Op.gate g) := mount_pure.commute g

lemma snd_separate {ι κ R : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Ring R] (X : Matrix κ κ R) :
    Port.snd.infM X = separate (fun _ : ι => X) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [Port.infM, Port.vary, Port.snd, Port.Fiber, separate_apply]

section
variable {S : Obj.{0}} [HIdx S] {K : Type} [Field K] {v : FinEmb K q}

lemma gate_info (g : Gate) : IsUnit (Op.gate g : Op S K Gate) ∧
    Ring.inverse (Op.gate g : Op S K Gate) = Op.gate g⁻¹ := by
  rw [← Op.control_const, Op.inverse_control, ← Op.control_const]
  exact ⟨Op.unit_control _, by (suffices q0 : ∀ {x6 : Type}, ∀ (capture : DecidableEq x6), @Eq (Matrix x6 x6 (MonoidAlgebra K Gate)) (@Matrix.diagonal x6 (MonoidAlgebra K Gate) _ _ (fun (i : x6) => @MonoidAlgebra.single K Gate _ ((fun
                                  (i : x6) => @Inv.inv Gate (@InvOneClass.toInv Gate (@DivInvOneMonoid.toInvOneClass Gate (@DivisionMonoid.toDivInvOneMonoid Gate (@Group.toDivisionMonoid Gate Gate.instGroup)))) ((fun (x : x6) =>
                                  g) i)) i) 1)) (Matrix.diagonal fun i => MonoidAlgebra.single ((fun x => g⁻¹) i) 1) from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   rename_i qi1 qi2
                                   let q4 := GermKit.U.standard Type
                                   let q8 := fixed Gate
                                   let q9 := Arr S q8
                                   let q10 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S
                                   have q20 := fun (q11 : ShelfModel.Stage) => have q18 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q11 S q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q12
                                     (@Transfer.Prog.models_empty q11) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gate) q14 (@Transfer.tr_std q11 Type Gate) :);
                                     have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q17 := (@Transfer.Prog.fits q11 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) (fun ρ x => g) q10 q9 (fun i =>
                                     ⟨PUnit.unit, q12 i⟩) q14 q16 :); (Transfer.doneBase q11 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type 1) Type) q18 :)
                                   have q21 := Transfer.doneClose _ _ q20
                                   let q22 := Transfer.Prog.read ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) (fun ρ x => g) q10 q9 q21
                                   let q23 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) q9 q10 q22
                                   have q41 := fun (q24 : ShelfModel.Stage) => have q39 := (fun (q25 : ShelfModel.Sample → Type) (q26 : Rep q24 S q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q25
                                     (@Transfer.Prog.models_empty q24) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gate) q27 (@Transfer.tr_std q24 Type Gate) :);
                                     have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :); have q38 := (fun (q30 : Reidx q24) (q31 : (i : ShelfModel.Sample) → q25 (q30.run i) → Gate) (q32 : Rep q30.stage q22 q31) =>
                                     have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q25 (q30.run i)) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx q26 q30) :); have q34 := (Transfer.Prog.models_push _
                                     (fun ρ => ρ.2 → Gate) q9 _ q22 _ q31 q33 q32 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gate) q33 (@Transfer.tr_std q30.stage Type Gate) :);
                                     have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q37 := (@Transfer.Prog.fits q30.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)) (fun ρ => ρ.1.2 → Gate) (fun ρ i =>
                                     (ρ.2 i)⁻¹) q23 q9 (fun i => ⟨⟨PUnit.unit, q25 (q30.run i)⟩, q31 i⟩) q34 q36 :); (Transfer.doneBase q30.stage _ q37 :) :); (Transfer.discharge _ _ q9 _ _ q29 q38 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type 1) Type) q39 :)
                                   have q42 := Transfer.doneClose _ _ q41
                                   let q43 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)) (fun ρ => ρ.1.2 → Gate) (fun ρ i => (ρ.2 i)⁻¹) q23 q9 q42
                                   have q44 := @Op.control._proof_1 S qi1 K Gate qi2 Gate.instGroup q43
                                   have q57 := fun (q48 : ShelfModel.Stage) => have q55 := (fun (q49 : ShelfModel.Sample → Type) (q50 : Rep q48 S q49) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q49
                                     (@Transfer.Prog.models_empty q48) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gate) q51 (@Transfer.tr_std q48 Type Gate) :);
                                     have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q52 :); have q54 := (@Transfer.Prog.fits q48 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) (fun ρ x => g⁻¹) q10 q9 (fun i =>
                                     ⟨PUnit.unit, q49 i⟩) q51 q53 :); (Transfer.doneBase q48 _ q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48 (Type 1) Type) q55 :)
                                   have q58 := Transfer.doneClose _ _ q57
                                   let q59 := Transfer.Prog.read ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) (fun ρ x => g⁻¹) q10 q9 q58
                                   have q60 := @Op.control._proof_1 S qi1 K Gate qi2 Gate.instGroup q59
                                   have q70 := fun (q1 : ShelfModel.Stage) => have q68 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q66 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → DecidableEq (q2
                                     (q5.run i))) (q7 : Rep q5.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q5.run i))) idxDec q6) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
                                     (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ q6 q45 q7 :);
                                     have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Gate) q9 _ q43 _ (fun i i_1 => g⁻¹) q46 (@Transfer.Prog.rep_read _ _ _ _ q23 q9 q42 _ (@Transfer.Prog.models_push _ _ _ q9 q10 q22 _ _ q45
                                     (@Transfer.Prog.rep_read _ _ _ _ q10 q9 q21 _ q45))) :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ q60 _ (@Transfer.Prog.models_push _ _ _ q9 _ q59 _ _ q46
                                     (@Transfer.Prog.rep_read _ _ _ _ q10 q9 q58 _ q45)) :); have q62 := (Transfer.tr_eq _ _ (Op.control q43) (Op.control q59) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q44 _ q47) q61 :); have q64 := (fun
                                     (q63 : ShelfModel.Sample) => @q0 (q2 (q5.run q63)) (q6 q63) :); (Transfer.doneBase q5.stage _ (Transfer.finish _ _ q62 q64) :) :); (Transfer.discharge _ _ (DecEqObj S) _ _
                                     (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q66 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q68 :)
                                   exact Transfer.doneClose _ _ q70); rename_i qc1 _; clear S qc1 gate_info; intro S capture); rfl⟩

def Robust (v : FinEmb K q) (X : Op S K Gate) : Prop := IsUnit X ∧ At v X

lemma Robust.mul {X Y : Op S K Gate} (h : Robust v X) (k : Robust v Y) :
    Robust v (X * Y) :=
  ⟨h.1.mul k.1, h.2.1.mul k.2.1, by
    rw [Ring.inverse_mul (.inl h.1)]
    exact k.2.2.mul h.2.2⟩

lemma Robust.inverse {X : Op S K Gate} (h : Robust v X) :
    Robust v (Ring.inverse X) :=
  ⟨h.1.ringInverse, h.2.2, by rw [Ring.inverse_inverse h.1]; exact h.2.1⟩

end

lemma mount_robust (h : (@Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × DecidableEq (delta% (delta% ρ.1).2)) × Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) D.K) (fun
  (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × DecidableEq (delta% (delta% ρ.1).2)) × Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) D.K) => @And (@IsUnit (Matrix
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) D.K) (@Semiring.toMonoid (Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) D.K)
  (@Matrix.semiring (delta% (delta% (delta% (delta% ρ.1).1).1).2) D.K _ (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2))) (delta% ρ.2)) (@LocalBoth q D.K _ (delta% (delta% (delta% (delta% ρ.1).1).1).2)
  (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) v (delta% ρ.2))) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × DecidableEq (delta% (delta% ρ.1).2)) (fun ρ => Matrix
  (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) D.K) (HMatrix A A D.K) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) (fun ρ => DecidableEq (delta% (delta% ρ.1).2)) (DecEqObj A)
  (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype (delta% ρ.2)) (FintObj A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) idxFin) idxDec) X))) :
    Robust v (mount D p X) := by
  obtain ⟨Y,h₁,h₂,fx,fy⟩ :
      ∃ Y, X * Y = 1 ∧ Y * X = 1 ∧ (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) D.K) (fun ρ => LocalMat v (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix (delta% ρ.2)
        (delta% ρ.2) D.K) (HMatrix A A D.K) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) X)) ∧ 
                                                     (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) D.K) (fun ρ => LocalMat v (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                       Matrix (delta% ρ.2) (delta% ρ.2) D.K) (HMatrix A A D.K) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) Y)) := by
    (suffices qqq0 : ∀ {A : Type} (capture : Fintype A) (capture_1 : DecidableEq A) {X : Matrix A A D.K}, IsUnit X ∧ LocalBoth v X → ∃ (Y : Matrix A A D.K), X * Y = OfNat.ofNat (nat_lit 1) ∧ Y * X = OfNat.ofNat
       (nat_lit 1) ∧ LocalMat v X ∧ LocalMat v Y from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qqi1
        let qq4 := GermKit.U.standard Type
        let qq17 := HMatrix A A D.K
        have qq40 := @HMatrix.instOneElOfZero._proof_1 A D.K qqi1 instMulZeroClassOfSemiring.toZero D.field.toDivisionRing.toAddGroupWithOne.toOne
        have qq63 := fun (qq1 : ShelfModel.Stage) => have qq61 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 A qq2) => have qq59 := (fun (qq5 : Reidx qq1) (qq6 : (i : ShelfModel.Sample) → Fintype (qq2 (qq5.run i)))
          (qq7 : Rep qq5.stage (I := FintObj A) (α := fun (i : ShelfModel.Sample) => Fintype (qq2 (qq5.run i))) idxFin qq6) => have qq57 := (fun (qq8 : Reidx qq5.stage) (qq9 : (i : ShelfModel.Sample) → DecidableEq (qq2 (qq5.run
          (qq8.run i)))) (qq10 : Rep qq8.stage (I := DecEqObj A) (α := fun (i : ShelfModel.Sample) => DecidableEq (qq2 (qq5.run (qq8.run i)))) idxDec qq9) => have qq11 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ A _ (fun i => qq2
          (qq5.run (qq8.run i))) (@Transfer.Prog.models_empty qq8.stage) (Rep.reidx (Rep.reidx qq3 qq5) qq8) :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ A _ (fun i => qq2 (qq5.run (qq8.run i))) qq11 (Rep.reidx
          (Rep.reidx qq3 qq5) qq8) :); have qq13 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 D.K) _ _ qq12 :); have qq56 := (fun (qq14 : Reidx qq8.stage) (qq15 : (i : ShelfModel.Sample) → Matrix (qq2 (qq5.run (qq8.run
          (qq14.run i)))) (qq2 (qq5.run (qq8.run (qq14.run i)))) D.K) (qq16 : Rep qq14.stage X qq15) => have qq18 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq5) qq8) qq14 :); have qq19 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ A _
          (fun i => qq2 (qq5.run (qq8.run (qq14.run i)))) (@Transfer.Prog.models_empty qq14.stage) qq18 :); have qq20 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj A) _ idxFin _ (fun i => qq6 (qq8.run (qq14.run i))) qq19
          (Rep.reidx (Rep.reidx qq7 qq8) qq14) :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj A) _ idxDec _ (fun i => qq9 (qq14.run i)) qq20 (Rep.reidx qq10 qq14) :);
          have qq22 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 D.K) qq17 _ X _ qq15 qq21 qq16 :); have qq23 := (Transfer.Prog.tr_readProp _ (fun
          (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × DecidableEq ρ.1.2) × Matrix ρ.1.1.2 ρ.1.1.2 D.K) => @And (@IsUnit (Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) (@Semiring.toMonoid (Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K)
          (@Matrix.semiring ρ.1.1.1.2 D.K _ ρ.1.1.2 ρ.1.2)) ρ.2) (@LocalBoth q D.K _ ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 v ρ.2)) _ _ qq22 :); have qq55 := (fun (qq24 : Reidx qq14.stage) (qq25 : ∀ (i : ShelfModel.Sample), IsUnit (qq15
          (qq24.run i)) ∧ LocalBoth v (qq15 (qq24.run i))) => have qq26 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ A _ (fun i => qq2 (qq5.run (qq8.run (qq14.run (qq24.run i))))) (@Transfer.Prog.models_empty qq24.stage)
          (Rep.reidx qq18 qq24) :); have qq27 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ A _ (fun i => qq2 (qq5.run (qq8.run (qq14.run (qq24.run i))))) qq26 (Rep.reidx qq18 qq24) :); have qq28 := (Transfer.Prog.rep_readType _
          (fun ρ => Matrix ρ.1.2 ρ.2 D.K) _ _ qq27 :); have qq50 := (fun (qq29 : Obj.El qq17) (qq30 : Reidx qq24.stage) (qq31 : (i : ShelfModel.Sample) → Matrix (qq2 (qq5.run (qq8.run (qq14.run (qq24.run (qq30.run i)))))) (qq2 (qq5.run
          (qq8.run (qq14.run (qq24.run (qq30.run i)))))) D.K) (qq32 : Rep qq30.stage qq29 qq31) => have qq33 := (@HMatrix.mul._proof_1 A A A D.K Field.toSemifield.toDivisionSemiring.toSemiring qqi1 X qq29 :);
          have qq34 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ A _ (fun i => qq2 (qq5.run (qq8.run (qq14.run (qq24.run (qq30.run i)))))) (@Transfer.Prog.models_empty qq30.stage) (@Rep.reidx _ qq4 _ A _
          (Rep.reidx qq18 qq24) qq30) :); have qq35 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ A _ (fun i => qq2 (qq5.run (qq8.run (qq14.run (qq24.run (qq30.run i)))))) qq34 (Rep.reidx (Rep.reidx qq18 qq24) qq30) :);
          have qq36 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ A _ (fun i => qq2 (qq5.run (qq8.run (qq14.run (qq24.run (qq30.run i)))))) qq35 (Rep.reidx (Rep.reidx qq18 qq24) qq30) :); have qq37 := (Transfer.Prog.models_push _
          (fun ρ => Fintype ρ.1.2) (FintObj A) _ idxFin _ (fun i => qq6 (qq8.run (qq14.run (qq24.run (qq30.run i))))) qq36 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx qq7 qq8) qq14) qq24) qq30) :);
          have qq38 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 D.K) qq17 _ X _ (fun i => qq15 (qq24.run (qq30.run i))) qq37 (@Rep.reidx _ qq17 _ X _ (@Rep.reidx _ qq17 _ X qq15 qq16 qq24) qq30) :);
          have qq39 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 D.K) qq17 _ qq29 _ qq31 qq38 qq32 :); have qq41 := (Transfer.Prog.rep_read _ _ _ _ _ qq40 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ qq34
          (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx qq10 qq14) qq24) qq30)) :); have qq42 := (Transfer.tr_eq _ _ (X * qq29) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ qq33 _ qq39) qq41 :);
          have qq43 := (@HMatrix.mul._proof_1 A A A D.K Field.toSemifield.toDivisionSemiring.toSemiring qqi1 qq29 X :); have qq44 := (Transfer.Prog.rep_read _ _ _ _ _ qq43 _ (@Transfer.Prog.models_push _ _ _ qq17 _ X _ _
          (@Transfer.Prog.models_push _ _ _ qq17 _ qq29 _ qq31 qq37 qq32) (@Rep.reidx _ qq17 _ X _ (@Rep.reidx _ qq17 _ X qq15 qq16 qq24) qq30)) :); have qq45 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 D.K) qq17 _ X _
          (fun i => qq15 (qq24.run (qq30.run i))) qq34 (@Rep.reidx _ qq17 _ X _ (@Rep.reidx _ qq17 _ X qq15 qq16 qq24) qq30) :); have qq46 := (Transfer.Prog.tr_readProp _ (fun ρ => LocalMat v ρ.2) _ _ qq45 :);
          have qq47 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 D.K) qq17 _ qq29 _ qq31 qq34 qq32 :); have qq48 := (Transfer.Prog.tr_readProp _ (fun ρ => LocalMat v ρ.2) _ _ qq47 :); have qq49 := (Transfer.tr_and _ _ _ _
          (Transfer.tr_eq _ _ (qq29 * X) _ _ _ qq44 qq41) (Transfer.tr_and _ _ _ _ qq46 qq48) :); (Transfer.tr_and _ _ _ _ qq42 qq49 :) :); have qq51 := (@Transfer.tr_ex qq24.stage qq17 (fun i => Matrix (qq2 (qq5.run (qq8.run (qq14.run
          (qq24.run i))))) (qq2 (qq5.run (qq8.run (qq14.run (qq24.run i))))) D.K) (fun Y => X * Y = 1 ∧ Y * X = 1 ∧ Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 D.K) (fun ρ => LocalMat v ρ.2) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 D.K) qq17 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq4 Transfer.Prog.empty A) X) ∧ Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 D.K) (fun ρ =>
          LocalMat v ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 D.K) qq17 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq4 Transfer.Prog.empty A) Y)) (fun i Y => qq15 (qq24.run i) * Y = 1 ∧ Y * qq15
          (qq24.run i) = 1 ∧ LocalMat v (qq15 (qq24.run i)) ∧ LocalMat v Y) qq28 qq50 :); have qq53 := (fun (qq52 : ShelfModel.Sample) => qqq0 _ _ (qq25 qq52) :); (Transfer.doneBase qq24.stage _ (Transfer.finish _ _ qq51 qq53) :) :);
          (Transfer.dischargeProof _ _ _ h _ qq23 qq55 :) :); (Transfer.discharge _ _ qq17 _ _ qq13 qq56 :) :); (Transfer.discharge _ _ (DecEqObj A) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ qq4 _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx qq1 qq4 _ A qq2 qq3 qq5))) qq57 :) :); (Transfer.discharge _ _ (FintObj A) _ _ (@Transfer.Prog.rep_readType qq1 _ _ _ _ (@Transfer.Prog.models_push qq1
          (PUnit.{1}) _ qq4 _ A _ qq2 (@Transfer.Prog.models_empty qq1) qq3)) qq59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq61 :)
        exact Transfer.doneClose _ _ qq63); rename_i qqc0; clear A qqc0 p X mount_robust h; intro A capture capture X h)
    exact ⟨Ring.inverse X, Ring.mul_inverse_cancel _ h.1, Ring.inverse_mul_cancel _ h.1, h.2⟩
  let r : (HMatrix A A D.K)ˣ := ⟨X,Y,h₁,h₂⟩
  refine ⟨r.isUnit.map _, mount_local fx, ?_⟩
  rw [← map_inverse _ r.isUnit, Ring.inverse_unit]
  exact mount_local fy

lemma robust_gate (D : Script) (v : FinEmb D.K q) (g : Gate) :
    Robust v (Op.gate g : D.R) := by
  rw [Robust, At, (gate_info g).2]
  exact ⟨(gate_info g).1, (Op.good_gate (n := D.n) _).local v,
    (Op.good_gate (n := D.n) _).local v⟩

namespace Workshop
open EC

variable {E : EC.Geo} {u : Param} {M : Type} {D : ActData E u} {s : ℝ}
    (W : Workshop D s) (l : Layout u M) (S : Switch D.arena M) (i : u.Index)

lemma probe_both (X) :
    mount D.script W.probe X =
      mount D.script (W.both i) (hpInflate hpSnd X) := by
  rw [mount_apply, mount_apply, ← Op.inflate_ofMatrix, ← Op.inflate_subport,
    both, hpPair_snd]

lemma probe_bend (X) :
    Commute (mount D.script W.probe X) (W.bend l S i) := by
  rw [mount_apply, bend]
  exact (Op.pure_ofMatrix _).commute_inflate (W.orth_probe i).symm _

lemma probe_bend_inv (X) :
    Commute (mount D.script W.probe X) (Ring.inverse (W.bend l S i)) := by
  rw [mount_apply, bend_inv]
  exact (Op.pure_ofMatrix _).commute_inflate (W.orth_probe i).symm _

abbrev WheelIdx (D : ActData E u) (s : ℝ) (i : u.Index) :=
  Station u D.n s i ×ᵢ Probe u D.n s

def rawMat (P : Pt) (a : Option (Arc E D.K)) :
    HMatrix (WheelIdx D s i) (WheelIdx D s i) D.K :=
  Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => LeafMat (↥D.K) (Param.lvl u i) (upDy (Nat.cast (delta% ρ.2) * Param.jScale u s i)) (upDy (Nat.cast (delta% ρ.2) * (s * Param.L u ^ 2)))) (fun ρ => Fixture.forward (Switch.fixture S i) P a
    (upDy (Nat.cast (delta% ρ.2) * Param.jScale u s i)) (upDy (Nat.cast (delta% ρ.2) * (s * Param.L u ^ 2)))) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (delta% D.toSpectator.2)) (HMatrix (WheelIdx D s i)
    (WheelIdx D s i) ↥D.K) (by
      (set_option backward.isDefEq.respectTransparency false in
       let qq4 := D.n
       let qq19 := WheelIdx D s i
       have qq23 := @ActData.nf E u D
       have qq24 := @ActData.gal E u D
       have qq25 := Param.instNeZeroNatLvl u i
       have qq29 := fun (qq1 : ShelfModel.Stage) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Grid (Param.lvl u i))) _ (fun i_1 => Grid (Param.lvl u i)) (@Transfer.Prog.models_empty qq1)
         (@Transfer.tr_std qq1 Type (Grid (Param.lvl u i))) :); have qq27 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 qq4 qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ qq2
         (@Transfer.Prog.models_empty qq1) qq3 :); have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq4 _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq8 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 qq4
         (Param.jScale u s i)) _ qq7 :); have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Param.j u qq4 s i) _ (fun i_1 => upDy (Nat.cast (qq2 i_1) * Param.jScale u s i)) (@Transfer.Prog.models_empty qq1) qq8 :);
         have qq10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq9 :); have qq11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin (Param.j u qq4 s i)) _ (fun i_1 => Fin (upDy (Nat.cast
         (qq2 i_1) * Param.jScale u s i))) qq6 qq10 :); have qq12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq11 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
         (Station u qq4 s i) _ (fun i_1 => Grid (Param.lvl u i) × Fin (upDy (Nat.cast (qq2 i_1) * Param.jScale u s i))) (@Transfer.Prog.models_empty qq1) qq12 :); have qq14 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 qq4
         (s * Param.L u ^ 2 :)) _ qq7 :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Param.k u qq4 s) _ (fun i => upDy (Nat.cast (qq2 i) * (s * Param.L u ^ 2)) :) (@Transfer.Prog.models_empty qq1) qq14 :);
         have qq16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq15 :); have qq17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Probe u qq4 s) _ (fun i => Fin (upDy (Nat.cast
         (qq2 i) * (s * Param.L u ^ 2))) :) qq13 qq16 :); have qq18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq17 :); have qq20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq19 _
         (fun i_1 => (Grid (Param.lvl u i) × Fin (upDy (Nat.cast (qq2 i_1) * Param.jScale u s i))) × Fin (upDy (Nat.cast (qq2 i_1) * (s * Param.L u ^ 2))) :) (@Transfer.Prog.models_empty qq1) qq18 :);
         have qq21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq19 _ (fun i_1 => (Grid (Param.lvl u i) × Fin (upDy (Nat.cast (qq2 i_1) * Param.jScale u s i))) × Fin (upDy (Nat.cast
         (qq2 i_1) * (s * Param.L u ^ 2))) :) qq20 qq18 :); have qq22 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ qq21 :); have qq26 := (Transfer.Prog.fits _ ((fun ρ => LeafMat (↥D.K) (Param.lvl u i) (upDy
         (Nat.cast ρ.2 * Param.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * Param.L u ^ 2))) : ((_ : PUnit.{1}) × ℕ → Type)) :) ((fun ρ => Fixture.forward (Switch.fixture S i) P a (upDy (Nat.cast ρ.2 * Param.jScale u s i)) (upDy
         (Nat.cast ρ.2 * (s * Param.L u ^ 2))) : ((ρ : (_ : PUnit.{1}) × ℕ) → LeafMat (↥D.K) (Param.lvl u i) (upDy (Nat.cast ρ.2 * Param.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * Param.L u ^ 2))) :)) :) _
         (HMatrix qq19 qq19 ↥D.K) _ qq5 qq22 :); (Transfer.doneBase qq1 _ qq26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq27 :)
       exact Transfer.doneClose _ _ qq29))

lemma raw_mount (P a) :
    W.raw S i P a = mount D.script (W.both i) (rawMat S i P a) := rfl

lemma bend_robust (v : FinEmb D.K q) : Robust v (W.bend l S i) :=
  ⟨W.bend_unit .., (W.bend_good ..).local v, (W.bend_inv_good ..).local v⟩

variable {S i} {v : FinEmb D.K q} {P : Pt} {a : Option (Arc E D.K)}

lemma raw_robust (hp : (S.fixture i).Site P) (h : (S.fixture i).LocalPath v P a) :
    Robust v (W.raw S i P a) := by
  rw [raw_mount]
  apply mount_robust
  have hj := (u.j_sized D.large W.pos i).dyadic
  (suffices qqq0 : ∀ (capture : ℕ), (∃ k, upDy (Nat.cast capture * Param.jScale u s i) = Nat.cast 2 ^ k) → IsUnit (Fixture.forward (Switch.fixture S i) P a (upDy (Nat.cast capture * Param.jScale u s i)) (upDy
     (Nat.cast capture * (s * Param.L u ^ 2)))) ∧ LocalBoth v (Fixture.forward (Switch.fixture S i) P a (upDy (Nat.cast capture * Param.jScale u s i)) (upDy (Nat.cast capture * (s * Param.L u ^ 2)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let qq4 := D.n
      let qq12 := Param.j u qq4 s i
      let qq17 := Param.lvl u i
      let qq18 := GermKit.U.standard Type
      let qq19 := fixed (Grid qq17)
      let qq23 := HFin qq12
      let qq26 := Station u qq4 s i
      let qq30 := Param.k u qq4 s
      let qq33 := Probe u qq4 s
      let qq36 := ProdObj qq26 qq33
      have qq38 := Param.instNeZeroNatLvl u i
      have qq39 := @instHIdxProdObj._proof_1 qq26 qq33 instHIdxProdObj (instHIdxHFin qq30)
      have qq40 := @instHIdxProdObj._proof_1 qq19 qq23 (instHIdxFixedOfFintypeOfDecidableEq (Grid qq17)) (instHIdxHFin qq12)
      have qq41 := @instHIdxFixedOfFintypeOfDecidableEq._proof_1 (Grid qq17) Grid.instFintype
      have qq50 := @instHIdxProdObj._proof_2 qq26 qq33 instHIdxProdObj (instHIdxHFin qq30)
      have qq51 := @instHIdxProdObj._proof_2 qq19 qq23 (instHIdxFixedOfFintypeOfDecidableEq (Grid qq17)) (instHIdxHFin qq12)
      have qq52 := @instHIdxFixedOfFintypeOfDecidableEq._proof_2 (Grid qq17) (fun a b => Subtype.instDecidableEq a b)
      let qq77 := WheelIdx D s i
      have qq81 := @ActData.nf E u D
      have qq82 := @ActData.gal E u D
      have qq86 := fun (qq61 : ShelfModel.Stage) => have qq65 := (Transfer.Prog.models_push _ (fun ρ => Type) qq18 _ qq19 _ (fun i => Grid qq17) (@Transfer.Prog.models_empty qq61) (@Transfer.tr_std qq61 Type (Grid qq17)) :);
        have qq84 := (fun (qq62 : ShelfModel.Sample → ℕ) (qq63 : Rep qq61 qq4 qq62) => have qq64 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ qq62 (@Transfer.Prog.models_empty qq61) qq63 :);
        have qq66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq4 _ qq62 (@Transfer.Prog.models_empty qq61) qq63 :); have qq67 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 qq4 (Param.jScale u s i)) _ qq66 :);
        have qq68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq12 _ (fun i_1 => upDy (Nat.cast (qq62 i_1) * Param.jScale u s i)) (@Transfer.Prog.models_empty qq61) qq67 :); have qq69 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ qq68 :); have qq70 := (Transfer.Prog.models_push _ (fun ρ => Type) qq18 _ qq23 _ (fun i_1 => Fin (upDy (Nat.cast (qq62 i_1) * Param.jScale u s i))) qq65 qq69 :); have qq71 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ qq70 :); have qq72 := (Transfer.Prog.models_push _ (fun ρ => Type) qq18 _ qq26 _ (fun i_1 => Grid qq17 × Fin (upDy (Nat.cast (qq62 i_1) * Param.jScale u s i))) (@Transfer.Prog.models_empty qq61) qq71 :);
        have qq73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq30 _ (fun i => upDy (Nat.cast (qq62 i) * (s * Param.L u ^ 2))) (@Transfer.Prog.models_empty qq61) (@Transfer.Prog.rep_read qq61 _ _ _ _ _ (dyLen._proof_1 qq4
        (s * Param.L u ^ 2)) _ qq66) :); have qq74 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq73 :); have qq75 := (Transfer.Prog.models_push _ (fun ρ => Type) qq18 _ qq33 _ (fun i => Fin (upDy (Nat.cast
        (qq62 i) * (s * Param.L u ^ 2)))) qq72 qq74 :); have qq76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq75 :); have qq78 := (Transfer.Prog.models_push _ (fun ρ => Type) qq18 _ qq77 _ (fun i_1 => (Grid qq17 × Fin
        (upDy (Nat.cast (qq62 i_1) * Param.jScale u s i))) × Fin (upDy (Nat.cast (qq62 i_1) * (s * Param.L u ^ 2)))) (@Transfer.Prog.models_empty qq61) qq76 :); have qq79 := (Transfer.Prog.models_push _ (fun ρ => Type) qq18 _ qq77 _
        (fun i_1 => (Grid qq17 × Fin (upDy (Nat.cast (qq62 i_1) * Param.jScale u s i))) × Fin (upDy (Nat.cast (qq62 i_1) * (s * Param.L u ^ 2)))) qq78 qq76 :); have qq80 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 ↥D.K) _ _ qq79 :); have qq83 := (@Transfer.Prog.fits qq61 ((_ : PUnit.{1}) × ℕ) (fun ρ => LeafMat (↥D.K) qq17 (upDy (Nat.cast ρ.2 * Param.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * Param.L u ^ 2)))) (fun ρ =>
        Fixture.forward (Switch.fixture S i) P a (upDy (Nat.cast ρ.2 * Param.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * Param.L u ^ 2)))) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty qq4) (HMatrix qq77 qq77 ↥D.K)
        (fun i => ⟨PUnit.unit, qq62 i⟩) qq64 qq80 :); (Transfer.doneBase qq61 _ qq83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq61 Type ℕ) qq84 :)
      have qq97 := fun (qq1 : ShelfModel.Stage) => have qq95 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 qq4 qq2) => have qq13 := (fun (qq5 : Obj.El (fixed ℕ)) (qq6 : Reidx qq1) (qq7 : ShelfModel.Sample → ℕ)
        (qq8 : Rep qq6.stage qq5 qq7) => have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq4 _ (fun i => qq2 (qq6.run i)) (@Transfer.Prog.models_empty qq6.stage) (Rep.reidx qq3 qq6) :);
        have qq10 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 qq4 (Param.jScale u s i)) _ qq9 :); have qq11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 qq5) _
        (@Transfer.Prog.models_push _ _ _ _ _ qq5 _ qq7 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq6.stage) (@Transfer.tr_std _ ℕ _)) qq8) :); (Transfer.tr_eq _ _ qq12 _ _ _ qq10 qq11 :) :);
        have qq14 := (@Transfer.tr_ex qq1 (fixed ℕ) (fun i => ℕ) (fun k => qq12 = 2 ^ k) (fun i_1 k => upDy (Nat.cast (qq2 i_1) * Param.jScale u s i) = Nat.cast 2 ^ k) (@Transfer.tr_std qq1 Type ℕ) qq13 :); have qq94 := (fun
        (qq15 : Reidx qq1) (qq16 : ∀ (i_1 : ShelfModel.Sample), ∃ k, upDy (Nat.cast (qq2 (qq15.run i_1)) * Param.jScale u s i) = Nat.cast 2 ^ k) => have qq20 := (Transfer.Prog.models_push _ (fun ρ => Type) qq18 _ qq19 _ (fun i => Grid qq17)
        (@Transfer.Prog.models_empty qq15.stage) (@Transfer.tr_std qq15.stage Type (Grid qq17)) :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq12 _ (fun i_1 => upDy (Nat.cast (qq2
        (qq15.run i_1)) * Param.jScale u s i)) (@Transfer.Prog.models_empty qq15.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 qq4 (Param.jScale u s i)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ qq4 _ _
        (@Transfer.Prog.models_empty qq15.stage) (@Rep.reidx qq1 _ _ _ qq2 qq3 qq15))) :); have qq22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq21 :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => Type) qq18 _ qq23 _
        (fun i_1 => Fin (upDy (Nat.cast (qq2 (qq15.run i_1)) * Param.jScale u s i))) qq20 qq22 :); have qq25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq24 :); have qq27 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) qq18 _ qq26 _ (fun i_1 => Grid qq17 × Fin (upDy (Nat.cast (qq2 (qq15.run i_1)) * Param.jScale u s i))) (@Transfer.Prog.models_empty qq15.stage) qq25 :); have qq28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq4 _
        (fun i => qq2 (qq15.run i)) (@Transfer.Prog.models_empty qq15.stage) (Rep.reidx qq3 qq15) :); have qq29 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 qq4 (s * Param.L u ^ 2)) _ qq28 :);
        have qq31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq30 _ (fun i => upDy (Nat.cast (qq2 (qq15.run i)) * (s * Param.L u ^ 2))) (@Transfer.Prog.models_empty qq15.stage) qq29 :);
        have qq32 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq31 :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => Type) qq18 _ qq33 _ (fun i => Fin (upDy (Nat.cast (qq2
        (qq15.run i)) * (s * Param.L u ^ 2)))) qq27 qq32 :); have qq35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq34 :); have qq37 := (Transfer.Prog.models_push _ (fun ρ => Type) qq18 _ qq36 _ (fun i_1 => (Grid qq17 × Fin
        (upDy (Nat.cast (qq2 (qq15.run i_1)) * Param.jScale u s i))) × Fin (upDy (Nat.cast (qq2 (qq15.run i_1)) * (s * Param.L u ^ 2)))) (@Transfer.Prog.models_empty qq15.stage) qq35 :); have qq42 := (Transfer.Prog.rep_read _ _ _ _ _ qq41 _
        (@Transfer.Prog.models_empty qq15.stage) :); have qq43 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj qq19) _ idxFin _ (fun i => inferInstance) qq24 qq42 :); have qq44 := (Transfer.Prog.rep_read _ _ _ _ _
        (instHIdxHFin._proof_1 qq12) _ qq21 :); have qq45 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj qq23) _ idxFin _ (fun i_1 => inferInstance) qq43 qq44 :); have qq46 := (Transfer.Prog.models_push _ (fun ρ =>
        Fintype ρ.1.2) (FintObj qq26) _ idxFin _ (fun i_1 => inferInstance) qq34 (Transfer.Prog.rep_read _ _ _ _ _ qq40 _ qq45) :); have qq47 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 qq30) _ qq31 :);
        have qq48 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj qq33) _ idxFin _ (fun i => inferInstance) qq46 qq47 :); have qq49 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj qq36) _ idxFin _
        (fun i_1 => inferInstance) qq37 (Transfer.Prog.rep_read _ _ _ _ _ qq39 _ qq48) :); have qq53 := (Transfer.Prog.rep_read _ _ _ _ _ qq52 _ (@Transfer.Prog.models_empty qq15.stage) :); have qq54 := (Transfer.Prog.models_push _
        (fun ρ => DecidableEq ρ.1.2) (DecEqObj qq19) _ idxDec _ (fun i => inferInstance) qq24 qq53 :); have qq55 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_2 qq12) _ qq21 :); have qq56 := (Transfer.Prog.models_push _
        (fun ρ => DecidableEq ρ.1.2) (DecEqObj qq23) _ idxDec _ (fun i_1 => inferInstance) qq54 qq55 :); have qq57 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj qq26) _ idxDec _ (fun i_1 => inferInstance) qq34
        (Transfer.Prog.rep_read _ _ _ _ _ qq51 _ qq56) :); have qq58 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_2 qq30) _ qq31 :); have qq59 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2)
        (DecEqObj qq33) _ idxDec _ (fun i => inferInstance) qq57 qq58 :); have qq60 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj qq36) _ idxDec _ (fun i_1 => inferInstance) qq49
        (Transfer.Prog.rep_read _ _ _ _ _ qq50 _ qq59) :); have qq87 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => qq2 (qq15.run i)) (@Transfer.Prog.models_empty qq15.stage) (Rep.reidx qq3 qq15) :);
        have qq88 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq86) _ qq87 :); have qq89 := (@Transfer.Prog.models_push qq15.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × DecidableEq ρ.1.2) (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.1.2 (ActData.script D).K) (HMatrix qq36 qq36 (ActData.script D).K) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) (fun ρ => DecidableEq ρ.1.2) (DecEqObj qq36) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.2) (FintObj qq36) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq18 Transfer.Prog.empty qq36) idxFin) idxDec) (rawMat S i P a) (fun i_1 => ⟨⟨⟨PUnit.unit, (Grid qq17 × Fin (upDy (Nat.cast
        (qq2 (qq15.run i_1)) * Param.jScale u s i))) × Fin (upDy (Nat.cast (qq2 (qq15.run i_1)) * (s * Param.L u ^ 2)))⟩, inferInstance⟩, inferInstance⟩) (fun i_1 => Fixture.forward (Switch.fixture S i) P a (upDy (Nat.cast (qq2
        (qq15.run i_1)) * Param.jScale u s i)) (upDy (Nat.cast (qq2 (qq15.run i_1)) * (s * Param.L u ^ 2)))) qq60 qq88 :); have qq90 := (Transfer.Prog.tr_readProp _ (fun
        (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × DecidableEq ρ.1.2) × Matrix ρ.1.1.2 ρ.1.1.2 (ActData.script D).K) => @And (@IsUnit (Matrix ρ.1.1.1.2 ρ.1.1.1.2 (ActData.script D).K) (@Semiring.toMonoid
        (Matrix ρ.1.1.1.2 ρ.1.1.1.2 (ActData.script D).K) (@Matrix.semiring ρ.1.1.1.2 ((ActData.script D).K) _ ρ.1.1.2 ρ.1.2)) ρ.2) (@LocalBoth q ((ActData.script D).K) _ ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 v ρ.2)) _ _ qq89 :); have qq92 := (fun
        (qq91 : ShelfModel.Sample) => qqq0 _ (qq16 qq91) :); (Transfer.doneBase qq15.stage _ (Transfer.finish _ _ qq90 qq92) :) :); (Transfer.dischargeProof _ _ _ hj _ qq14 qq94 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq95 :)
      exact Transfer.doneClose _ _ qq97); clear hj; intro capture hj)
  exact ⟨hp.forward_unit a hj _, h _ hj _⟩

lemma term_robust (hp : (S.fixture i).Site P) (h : (S.fixture i).LocalPath v P a) :
    Robust v (W.term l S i P a) :=
  ((W.bend_robust l S i v).inverse.mul (W.raw_robust hp h)).mul (W.bend_robust ..)

lemma ride_at (σ) (P : u.Index → Pt) (a : u.Index → Option (Arc E D.K))
    (hp : ∀ i, (S.fixture i).Site (P i)) (h : ∀ i, (S.fixture i).LocalPath v (P i) (a i)) :
    At v (W.ride l S σ P a) := by
  suffices Robust v (W.ride l S σ P a) from this.2
  unfold ride
  induction wheel u with
  | nil => simpa using robust_gate D.script v ((perm D l σ)⁻¹)
  | cons i _ ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc]
    exact (W.term_robust l (hp i) (h i)).mul ih

lemma center_at (σ) (P : u.Index → Pt) (hp : ∀ i, (S.fixture i).Site (P i))
    (v : FinEmb D.K D.arena.p) :
    At v (W.ride l S σ P (fun _ => none)) :=
  W.ride_at l σ P _ hp (fun i => (hp i).local_none D.arena.need v)

end Workshop
end OAI.NumberTheory.ShaFiniteness.Jets
