-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Geo.Goal
public import OAI.NumberTheory.EllipticRank.Geo.Realize
public import OAI.NumberTheory.EllipticRank.Geo.Assemble

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

open ScaleSeq

open scoped SAM.Clock Stage in
set_option maxHeartbeats 4000000 in
abbrev Live.track {p : (fixed Stage)} (l : Live p) (h : EjS 2 ≤ G) : Track p G where
  dial := clock h
  rate := by
    have e : Nbar p = (((Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).n) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℕ) (by
                            (set_option backward.isDefEq.respectTransparency false in
                             have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                               (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.n) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                             exact Transfer.doneClose _ _ q8))) : ℕˢ) : ℝˢ) := by (suffices q0 : ∀ {p : Stage}, Stage.N p = Nat.cast p.n from (by
                                                                                      set_option backward.isDefEq.respectTransparency false in
                                                                                      have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Stage) (q8 : Rep q6 p q7) => have q9 := (Transfer.Prog.models_push _
                                                                                        (fun ρ => Stage) (fixed Stage) _ p _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.n) _
                                                                                        (fixed ℕ) _ q9 (@Transfer.tr_std q6 Type ℕ) :); (Transfer.doneBase q6 _ q10 :) :);
                                                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type Stage) q11 :)
                                                                                      have q14 := Transfer.doneClose _ _ q13
                                                                                      let q15 := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => ρ.2.n) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                                                                                        (fixed Stage) Transfer.Prog.empty p) (fixed ℕ) q14
                                                                                      have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _
                                                                                        (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (Nbar._proof_1 p) _ q4 :);
                                                                                        have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q15 _ (fun i => (q2 i).n) (@Transfer.Prog.models_empty q1)
                                                                                        (@Transfer.Prog.rep_read q1 _ _ _ _ _ q14 _ q4) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q15) _ q16 :);
                                                                                        have q18 := (Transfer.tr_eq _ _ (Nbar p) (hnatCast q15) _ _ q5 q17 :); have q20 := (Transfer.finish _ _ q18 (fun (q19 : ShelfModel.Sample) => @q0
                                                                                        (q2 q19)) :); (Transfer.doneBase q1 _ q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q21 :)
                                                                                      exact Transfer.doneClose _ _ q23); clear p l; intro p); rfl
    rw [e,l.size,N0,hnatCast_pow,q_clock]
  turn := l.turn
  tolerance := by
    have e : (clock h).N = (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => 2 * (delta% ρ.2).half) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℕ) (by
                               (set_option backward.isDefEq.respectTransparency false in
                                have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                  (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => 2 * ρ.2.half) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                                exact Transfer.doneClose _ _ q8))) := l.turn.symm
    apply le_trans _ (show ((clock h).N : ℝˢ)⁻¹ ≤ _ from by (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 : (Hy ℝ) := (hnatCast (SAM.Clock.N (clock h)))⁻¹
                                                             let q3 : (Hy ℝ) := hnatCast (SAM.Clock.M (clock h))
                                                             let q4 := q3⁻¹
                                                             have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                             have q7 := @Iff.mp _ (¬Tropic.Cmp q6 q3 (hnatCast (SAM.Clock.N (clock h))) (Tropic.Step.one q6)) (@Iff.refl _) (@And.right _ _ (@SAM.Clock.N_trigger G _))
                                                             have q8 := Tropic.Step.cmp_link q6 (Scale.v G) (hnatCast (SAM.Clock.N (clock h))) (Tropic.Step.one q6) (@And.left _ _ (@SAM.Clock.N_trigger G _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                             have q9 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h_1 => hnatCast (SAM.Clock.N
                                                                                                  (clock h))) fun h => q2)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q3) fun h => q4) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q3)
                                                               fun h => Tropic.Op.sub q6 q2 q4)) }) 1 (hnatCast (SAM.Clock.N (clock h))) 13 rfl rfl
                                                             have q10 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h_1 => hnatCast (SAM.Clock.N
                                                                                                   (clock h))) fun h => q2)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q3) fun h => q4) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q3)
                                                               fun h => Tropic.Op.sub q6 q2 q4)) }) 2 q2 13 rfl rfl
                                                             have q11 := Tropic.Mag.ofInv _ _ _ _ q9 _ _ q10 (@Eq.refl (Hy ℝ) q2) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                             have q12 := Tropic.Mag.ofUnit _ _ q3 _ (Tropic.Mag.negUnit _ _ _ q11)
                                                             have q13 := @Iff.mp _ (¬Tropic.Cmp q6 (hnatCast (SAM.Clock.S (clock h))) q3 (Tropic.Step.one q6)) (@Iff.refl _) (@And.right _ _ (@SAM.Clock.M_trigger G _))
                                                             have q14 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h_1 => hnatCast (SAM.Clock.N
                                                                                                   (clock h))) fun h => q2)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q3) fun h => q4) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q3)
                                                               fun h => Tropic.Op.sub q6 q2 q4)) }) 3 q3 13 rfl rfl
                                                             have q15 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h_1 => hnatCast (SAM.Clock.N
                                                                                                   (clock h))) fun h => q2)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q3) fun h => q4) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q3)
                                                               fun h => Tropic.Op.sub q6 q2 q4)) }) 4 q4 13 rfl rfl
                                                             have q16 := Tropic.Mag.ofInv _ _ _ _ q14 _ _ q15 (@Eq.refl (Hy ℝ) q4) (Tropic.Step.cmp_z _ _ _ _ q13)
                                                             have q17 := Tropic.Mag.ofUnit _ _ q3 _ q16
                                                             have q18 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q3 _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 _ 13 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q12 _ q17)
                                                             have q20 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 6 _ 13 rfl rfl) q4 _ q15 q2 _ q10
                                                               (@Tropic.Op.subRow q6 q2 q4)))
                                                             have q24 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h_1 => hnatCast (SAM.Clock.N
                                                                                                   (clock h))) fun h => q2)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q3) fun h => q4) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q3)
                                                               fun h => Tropic.Op.sub q6 q2 q4)) }) 6 (Tropic.Op.sub q6 q2 q4) 13 rfl rfl
                                                             have q28 := Iff.mpr (Tropic.Step.inv_good q6 q3 q4 rfl true false) (trop_hnatCast (SAM.Clock.M (clock h)))
                                                             have q30 := fun (q27 : Tropic.Good q6 true true q4) => have q29 := (Iff.mp (Tropic.Step.inv_good q6 q3 q4 rfl false false) (Tropic.Step.sign_zero _ _ q28 q27) :);
                                                               (Tropic.Step.cmp_z _ _ _ _ q13 q29 :)
                                                             have q35 := fun (q33 : Tropic.Good q6 false false q4) => Tropic.Step.cmp_z _ _ _ _ q13 (@Iff.mp _ _ (Tropic.Step.inv_good q6 q3 q4 rfl false false) q33)
                                                             have q40 := fun (q1 : ¬q2 ≤ q4) => have q23 := (fun (q21 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q2 q4)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q2 q4)
                                                               (@Tropic.Step.sign_cover q6 _ q21)) :); have q25 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q24 (Classical.byContradiction q23) :); have q32 := (fun (q19 : ¬Tropic.Cmp q6
                                                               (Tropic.Step.two q6) q4 q2) => have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q10 q19)
                                                               (Tropic.Pack.spot (Nat.pow 13 6)) q25 :); (Tropic.Lin.finish q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1
                                                                                                                                    (fun h_1 => hnatCast (SAM.Clock.N (clock h))) fun h => q2)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                               q3) fun h => q4) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q3) fun h => Tropic.Op.sub q6 q2 q4)) }) true q4 true (Tropic.Pack.spot (Nat.pow 13 4)) q15 (Tropic.Pack.plus
                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))
                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q26) 0
                                                               (@Tropic.checked q6 _ _ 13 rfl rfl) q30 :) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ q10 (Classical.byContradiction q32) q35 (Tropic.Mag.twoMark q6 q3) :);
                                                               have q37 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q3 _ q3 _ q14 _ _ (@Tropic.spot_intro q6 _ 5 _ 13 rfl rfl) (@Tropic.Step.cost_lb q6 q3)
                                                               (Tropic.Step.cmp_z _ _ _ _ q13) (@Tropic.Mag.twoMark q6 q3)) _ q36 :); have q38 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q3 q3 _
                                                               (@Tropic.spot_intro q6 _ 5 _ 13 rfl rfl) (@Tropic.Mag.rootMark q6 q3)) _ q37 :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _
                                                               (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@SAM.Clock.N_trigger G _))) q8 _ (Tropic.Mag.plus _ _ _ _ q18 _ q38)
                                                               (@Tropic.checked q6 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q39 :)
                                                             exact Classical.byContradiction q40))
    rw [e]
    (suffices q0 : ∀ {x8 : Stage}, @LE.le ℝ Real.instPreorder.toLE ((Stage.e x8).s ^ 2) ((Nat.cast (2 * x8.half))⁻¹) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Stage) (q6 : Rep q4 p q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q5
          (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) ((fun ρ => (Stage.e ρ.2).s ^ 2 : ((_ : PUnit.{1}) × Stage → ℝ)) :) _ (fixed ℝ) _ q7 (@Transfer.tr_std q4 Type ℝ) :);
          (Transfer.doneBase q4 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Stage) q9 :)
        let q14 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
        have q15 := Transfer.doneClose _ _ q11
        have q24 := fun (q17 : ShelfModel.Stage) => have q22 := (fun (q18 : ShelfModel.Sample → Stage) (q19 : Rep q17 p q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q18
          (@Transfer.Prog.models_empty q17) q19 :); have q21 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => 2 * ρ.2.half) _ (fixed ℕ) _ q20 (@Transfer.tr_std q17 Type ℕ) :); (Transfer.doneBase q17 _ q21 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type Stage) q22 :)
        have q25 := Transfer.doneClose _ _ q24
        let q26 := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => 2 * ρ.2.half) q14 (fixed ℕ) q25
        let q27 : (Hy ℝ) := hnatCast q26
        have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Transfer.Prog.read
          ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => (Stage.e ρ.2).s ^ 2) q14 (fixed ℝ) q15 :) _ (fun i => (Stage.e (q2 i)).s ^ 2 :) (@Transfer.Prog.models_empty q1) q13 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q26 _ (fun i => 2 * (q2 i).half) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q12) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q26) _ q28 :);
          have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q27 _ (fun i => Nat.cast (2 * (q2 i).half)) (@Transfer.Prog.models_empty q1) q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instInvHy._proof_1 ℝ Real.instInv q27) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q27⁻¹) _ (fun i => (Nat.cast (2 * (q2 i).half))⁻¹) q16 q31 :); have q33 := (Transfer.Prog.tr_readProp _
          (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q32 :); have q35 := (Transfer.finish _ _ q33 (fun (q34 : ShelfModel.Sample) => @q0 (q2 q34)) :); (Transfer.doneBase q1 _ q35 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q36 :)
        exact Transfer.doneClose _ _ q38); clear p l e; intro p); (set_option backward.isDefEq.respectTransparency false in
                                                                   let q2 : ℝ := Nat.cast (2 * p.half)
                                                                   let q3 := q2⁻¹
                                                                   let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                   let q6 : ℝ := Cash.Proof.pre (Nat.cast p.half) 1 Cash.Proof.eps
                                                                   let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                                                   let q8 := Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps
                                                                   let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                                                   let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.L 1 Cash.Proof.eps)
                                                                   let q11 := Cash.Proof.pre (Cash.L.Lg q10) 1 Cash.Proof.eps
                                                                   let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                                                                   have q14 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q15 := Cash.Proof.left0 _ _ _ _ _ q14 (@Cash.Proof.azl ℝ q5 q7)
                                                                   have q16 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
                                                                   have q17 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q17
                                                                   have q19 := @Cash.Proof.ajs ℝ q5 q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                   have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast p.half)) q18 q19
                                                                   have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 (Stage.half_pos p)
                                                                   have q22 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q23 := Cash.Proof.both _ _ _ _ _ _ _ q14 q22 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q24 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q25 := Cash.Proof.both _ _ _ _ _ _ _ q17 q24 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q26 := Cash.L.negD _ _ 6 q25 (Cash.L.negD _ _ 5 q23 (Cash.L.packD _ _ q21))
                                                                   have q28 := fun (q13 : Cash.L.D q7 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7) (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q15
                                                                     (@Cash.Proof.azr ℝ q5 q9) _ 1 5 _ q13 q16 q26 (@Cash.L.topD ℝ q5 q9) rfl
                                                                   have q29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q10 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ q7 _
                                                                     (@Cash.Proof.normAtom ℝ q5 (Nat.cast p.half)) q22) (@Cash.Proof.ajs ℝ _ q10 _)) (Stage.half_le p)
                                                                   have q30 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre p.L 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q31 := Cash.Proof.both _ _ _ _ _ _ _ q24 q30 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q32 := Cash.L.negD _ _ 6 (@Cash.Proof.both ℝ _ q7 _ _ q10 _ _ _ q22 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (Cash.L.negD _ _ 5 q31
                                                                     (Cash.L.packD _ _ q29))
                                                                   have q33 := Cash.Proof.left0 _ _ _ _ _ q24 (@Cash.Proof.azl ℝ q5 q10)
                                                                   have q34 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                                                   have q36 := Cash.Proof.left0 _ _ _ _ _ q34 (@Cash.Proof.azl ℝ q5 q35)
                                                                   have q37 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q38 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q39 := Cash.Proof.both _ _ _ _ _ _ _ q37 q38 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q41 := fun (q4 : Cash.L.D (Cash.Proof.node q9 q12) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q10)
                                                                     (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7) q33 q36 _ _ 5 2 (@Cash.L.topD ℝ q5 q10) (Cash.L.refute _ _ q28) q32 (Cash.L.negD _ _ _ q39 q4) (@Eq.refl Bool true)
                                                                   let q42 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                                                   have q43 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q42 q35) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q39 (Cash.L.refute _ _ q41))
                                                                   have q44 := @Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                                                                   have q45 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                                   have q46 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q47 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                                   have q48 := Cash.L.log2Upper _ _ q45 (Cash.Proof.left1 _ _ _ _ _ q46 q47)
                                                                   have q49 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                   have q50 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                   have q51 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q50 rfl
                                                                   have q52 := Cash.Proof.mulL _ _ _ _ _ _ q49 q51 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q53 := Cash.L.posScaleD _ _ _ 1 q44 q52 (Cash.L.packD _ _ q48)
                                                                   have q54 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                     (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q53
                                                                   have q55 := @Cash.Proof.hpos ℝ q5 (⟨96090123561662364310699632879, 0, 49999999⟩) rfl
                                                                   have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨96090123561662364310699632879, 0, 49999999⟩) (⟨96090123561662364310699632879, 0, 49999999⟩)
                                                                     (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                   have q57 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨96090123561662364310699632879, 0, 49999999⟩) (⟨0, 2772574857056330685282, 0⟩) q50 rfl
                                                                   have q58 := Cash.Proof.mulL _ _ _ _ _ _ q56 q57 (@Cash.Proof.aj ℝ _ _ _)
                                                                   let q60 : ℝ := Nat.cast (Stage.A p)
                                                                   let q61 := Cash.Proof.pre q60 1 Cash.Proof.eps
                                                                   let q62 := Cash.Proof.leaf ⟨1, 0, 0⟩ q61
                                                                   let q63 := Cash.Proof.pre (Cash.L.Lg q62) 1 Cash.Proof.eps
                                                                   let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ q63
                                                                   let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 500 Cash.Proof.eps)
                                                                   let q66 := Cash.Proof.pre (Cash.L.Lg q65) 1 Cash.Proof.eps
                                                                   let q67 := Cash.Proof.node q64 (Cash.Proof.leaf ⟨0, 1, 0⟩ q66)
                                                                   have q68 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q5 (Stage.N p))
                                                                   have q69 := Cash.Proof.preB (Stage.N p) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 rfl
                                                                   have q71 := Cash.Proof.preB (Stage.N p) _ _ _ 2 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 rfl
                                                                   have q73 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q68 q70) (@Cash.Proof.normAtom ℝ q5 (Stage.N p)) q72
                                                                   have q74 := Cash.Proof.preB (Stage.N p) _ _ _ 3 3 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 rfl
                                                                   have q76 := Cash.Proof.preB (Stage.N p) _ _ _ 6 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 rfl
                                                                   have q78 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q73 q75) (@Cash.Proof.normAtom ℝ q5 (Stage.N p)) q77
                                                                   have q79 := Cash.Proof.preB (Stage.N p) _ _ _ 7 7 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 rfl
                                                                   have q81 := Cash.Proof.preB (Stage.N p) _ _ _ 14 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 rfl
                                                                   have q83 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q78 q80) (@Cash.Proof.normAtom ℝ q5 (Stage.N p)) q82
                                                                   have q84 := Cash.Proof.preB (Stage.N p) _ _ _ 15 15 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q84 rfl
                                                                   have q86 := Cash.Proof.preB (Stage.N p) _ _ _ 30 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 rfl
                                                                   have q88 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q83 q85) (@Cash.Proof.normAtom ℝ q5 (Stage.N p)) q87
                                                                   have q89 := Cash.Proof.preB (Stage.N p) _ _ _ 31 31 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q89 rfl
                                                                   have q91 := Cash.Proof.preB (Stage.N p) _ _ _ 62 62 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 rfl
                                                                   have q93 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q88 q90) q92
                                                                   have q94 := Cash.Proof.preB (Stage.N p) _ _ _ 124 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 rfl
                                                                   have q96 := Cash.Proof.powSucc _ _ _ _ _ q93 (@Cash.Proof.normAtom ℝ q5 (Stage.N p)) q95
                                                                   have q97 := Cash.Proof.preB (Stage.N p) _ _ _ 125 125 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 rfl
                                                                   have q99 := Cash.Proof.preB (Stage.N p) _ _ _ 250 250 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q99 rfl
                                                                   have q101 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q96 q98) q100
                                                                   have q102 := @Cash.Proof.cLeaf ℝ q5 q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q103 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q60) q102
                                                                   have q104 := @Cash.Proof.aj ℝ q5 q65 (Cash.Proof.leaf ⟨0, 1, 0⟩ q61)
                                                                   have q105 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q101 q103 q104) (Stage.cast_A p)
                                                                   have q106 := @Cash.Proof.cLeaf ℝ q5 q61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q107 := Cash.Proof.left1 _ _ _ _ _ q106 (@Cash.Proof.azr ℝ q5 q65)
                                                                   have q108 := @Cash.Proof.cLeaf ℝ q5 q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q109 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q66)
                                                                   have q110 := @Cash.Proof.cLeaf ℝ q5 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q111 := @Cash.Proof.cLeaf ℝ q5 q66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q112 := @Cash.Proof.both ℝ _ q64 (Cash.Proof.leaf ⟨0, 1, 0⟩ q66) (Cash.Proof.leaf ⟨0, 1, 0⟩ q63) (Cash.Proof.leaf
                                                                     ⟨1, 0, 0⟩ q66) Cash.Proof.z Cash.Proof.z Cash.Proof.z q110 q111 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q114 := fun (q59 : Cash.L.D q67 3) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q65)
                                                                     (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q62) q107 (Cash.Proof.left0 _ _ _ _ _ q108 q109) _ _ 4 3 (@Cash.L.topD ℝ q5 q65) (@Cash.L.topD ℝ q5 q62)
                                                                     (Cash.L.packD _ _ q105) (Cash.L.negD _ _ _ q112 q59) (@Eq.refl Bool true)
                                                                   have q115 := @Cash.L.unpackD ℝ q5 q67 Cash.Proof.Kind.eq (Cash.L.refute _ _ q114)
                                                                   have q116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1999990000, 0, 0⟩) (⟨1999990000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q63) (@Eq.refl Bool true)
                                                                   have q117 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1999990000, 0, 0⟩) (⟨0, 1999990000, 0⟩) (@Cash.Proof.epsR ℝ q5 q66) rfl
                                                                   have q118 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1999990000, 0, 0⟩ q63) (Cash.Proof.leaf ⟨0, 1999990000, 0⟩ q66)
                                                                   have q119 := Cash.Proof.heqMul _ _ _ q115 (Cash.Proof.mulL _ _ _ _ _ _ q116 q117 q118)
                                                                   have q120 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q54 q55 q58) q119 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _
                                                                     (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                   let q121 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 1 Cash.Proof.eps)
                                                                   let q122 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 2 Cash.Proof.eps)
                                                                   let q123 := Cash.Proof.pre (Cash.L.Lg q121) 1 Cash.Proof.eps
                                                                   have q124 := @Cash.Proof.aLeaf ℝ q5 q123 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q125 := @Cash.Proof.cLeaf ℝ q5 q123 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   let q126 := Cash.Proof.pre (Cash.L.Lg q122) 1 Cash.Proof.eps
                                                                   let q127 := Cash.Proof.leaf ⟨1, 0, 0⟩ q126
                                                                   have q128 := Cash.Proof.left1 _ _ _ _ _ q125 (@Cash.Proof.azr ℝ q5 q127)
                                                                   have q129 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q121) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q122) q70 q124 q128
                                                                   have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨255998720000, 0, 0⟩) (⟨255998720000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q126) (@Eq.refl Bool true)
                                                                   have q131 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨255998720000, 0, 0⟩) (⟨0, 511997440000, 0⟩) (@Cash.Proof.epsR ℝ q5 q123) rfl
                                                                   let q132 := Cash.Proof.leaf ⟨255998720000, 0, 0⟩ q126
                                                                   have q133 := @Cash.Proof.aj ℝ q5 q132 (Cash.Proof.leaf ⟨0, 511997440000, 0⟩ q123)
                                                                   have q134 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q129)) (Cash.Proof.mulL _ _ _ _ _ _ q130 q131 q133)
                                                                   let q135 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 125 Cash.Proof.eps)
                                                                   let q136 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 250 Cash.Proof.eps)
                                                                   let q137 := Cash.Proof.pre (Cash.L.Lg q135) 1 Cash.Proof.eps
                                                                   have q138 := @Cash.Proof.aLeaf ℝ q5 q137 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q139 := @Cash.Proof.cLeaf ℝ q5 q137 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   let q140 := Cash.Proof.pre (Cash.L.Lg q136) 1 Cash.Proof.eps
                                                                   let q141 := Cash.Proof.leaf ⟨1, 0, 0⟩ q140
                                                                   have q142 := Cash.Proof.left1 _ _ _ _ _ q139 (@Cash.Proof.azr ℝ q5 q141)
                                                                   have q143 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q135) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q136) q98 q138 q142
                                                                   have q144 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3999980000, 0, 0⟩) (⟨3999980000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q140) (@Eq.refl Bool true)
                                                                   have q145 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨3999980000, 0, 0⟩) (⟨0, 7999960000, 0⟩) (@Cash.Proof.epsR ℝ q5 q137) (@Eq.refl Bool true)
                                                                   let q146 := Cash.Proof.leaf ⟨0, 7999960000, 0⟩ q137
                                                                   have q147 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨3999980000, 0, 0⟩ q140) q146
                                                                   have q148 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q143)) (Cash.Proof.mulL _ _ _ _ _ _ q144 q145 q147)
                                                                   have q149 := Cash.Proof.hadd _ _ _ _ _ q134 q148 (@Cash.Proof.both ℝ _ q132 _ _ q146 _ _ _ (@Cash.Proof.aj ℝ _ q132 _) (@Cash.Proof.aj ℝ _ _ q146) (@Cash.Proof.aj ℝ _ _ _))
                                                                   have q150 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q120 q149 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                                     (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                                   have q151 := Cash.Proof.preB q60 _ _ _ 39 39 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q152 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q151 rfl
                                                                   let q153 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 39 Cash.Proof.eps)
                                                                   let q154 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 78 Cash.Proof.eps)
                                                                   let q155 := Cash.Proof.pre (Cash.L.Lg q153) 1 Cash.Proof.eps
                                                                   have q156 := @Cash.Proof.aLeaf ℝ q5 q155 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q157 := @Cash.Proof.cLeaf ℝ q5 q155 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   let q158 := Cash.Proof.pre (Cash.L.Lg q154) 1 Cash.Proof.eps
                                                                   let q159 := Cash.Proof.leaf ⟨1, 0, 0⟩ q158
                                                                   have q160 := Cash.Proof.left1 _ _ _ _ _ q157 (@Cash.Proof.azr ℝ q5 q159)
                                                                   have q161 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q153) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q154) q152 q156 q160
                                                                   have q162 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨25599872, 0, 0⟩) (⟨25599872, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q158) (@Eq.refl Bool true)
                                                                   have q163 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨25599872, 0, 0⟩) (⟨0, 51199744, 0⟩) (@Cash.Proof.epsR ℝ q5 q155) (@Eq.refl Bool true)
                                                                   let q164 := Cash.Proof.leaf ⟨25599872, 0, 0⟩ q158
                                                                   have q165 := @Cash.Proof.aj ℝ q5 q164 (Cash.Proof.leaf ⟨0, 51199744, 0⟩ q155)
                                                                   have q166 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q161)) (Cash.Proof.mulL _ _ _ _ _ _ q162 q163 q165)
                                                                   have q167 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q150 q166 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ q164 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q164)
                                                                     (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                   have q168 := @Cash.Proof.aLeaf ℝ q5 q140 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q169 := @Cash.Proof.cLeaf ℝ q5 q140 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q170 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q140) (Cash.Proof.leaf ⟨1, 0, 0⟩ q66) (Cash.Proof.leaf ⟨2, 0, 0⟩ q140) Cash.Proof.z (Cash.Proof.leaf
                                                                     ⟨1, 0, 0⟩ q66) q169 q109
                                                                   have q171 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q136) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q65) q100 q168 q170
                                                                   have q172 := @Cash.Proof.cLeaf ℝ q5 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q173 := Cash.Proof.both _ _ _ _ _ _ _ q169 q172 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q174 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q140) rfl
                                                                   have q175 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q66) rfl
                                                                   let q176 := Cash.Proof.leaf ⟨0, 1, 1⟩ q66
                                                                   have q177 := Cash.Proof.mulL _ _ _ _ _ _ q174 q175 (@Cash.Proof.aj ℝ q5 q141 q176)
                                                                   have q178 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q177 (Cash.L.negD _ _ 4 q173 (Cash.L.packD _ _ q171))
                                                                   have q179 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q141 q176) Cash.Proof.Kind.eq q178
                                                                   have q180 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3999980000, 0⟩) (⟨0, 3999980000, 0⟩) (@Cash.Proof.epsR ℝ q5 q140) rfl
                                                                   have q181 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 3999980000, 0⟩) (⟨1999990000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q66) rfl
                                                                   let q182 := Cash.Proof.leaf ⟨0, 3999980000, 0⟩ q140
                                                                   let q183 := Cash.Proof.leaf ⟨1999990000, 0, 0⟩ q66
                                                                   have q184 := Cash.Proof.mulL _ _ _ _ _ _ q180 q181 (@Cash.Proof.aj ℝ q5 q182 q183)
                                                                   let q185 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.L 1562 Cash.Proof.eps)
                                                                   let q186 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.L 3124 Cash.Proof.eps)
                                                                   have q187 := Cash.Proof.preB p.L _ _ _ 1562 1562 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q188 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q187 rfl
                                                                   let q189 := Cash.Proof.pre (Cash.L.Lg q185) 1 Cash.Proof.eps
                                                                   have q190 := @Cash.Proof.aLeaf ℝ q5 q189 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q191 := @Cash.Proof.cLeaf ℝ q5 q189 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   let q192 := Cash.Proof.pre (Cash.L.Lg q186) 1 Cash.Proof.eps
                                                                   let q193 := Cash.Proof.leaf ⟨1, 0, 0⟩ q192
                                                                   have q194 := Cash.Proof.left1 _ _ _ _ _ q191 (@Cash.Proof.azr ℝ q5 q193)
                                                                   have q195 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q185) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q186) q188 q190 q194
                                                                   have q196 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q192) (@Eq.refl Bool true)
                                                                   have q197 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨64, 0, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsR ℝ q5 q189) (@Eq.refl Bool true)
                                                                   let q198 := Cash.Proof.leaf ⟨64, 0, 0⟩ q192
                                                                   let q199 := Cash.Proof.leaf ⟨0, 128, 0⟩ q189
                                                                   have q200 := Cash.Proof.mulL _ _ _ _ _ _ q196 q197 (@Cash.Proof.aj ℝ q5 q198 q199)
                                                                   have q201 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q195)) q200
                                                                   let q203 := Cash.Proof.pre (Stage.e p).s 1 Cash.Proof.eps
                                                                   let q204 := Cash.Proof.leaf ⟨1, 0, 0⟩ q203
                                                                   let q205 := Cash.Proof.pre (Cash.L.Lg q204) 1 Cash.Proof.eps
                                                                   let q206 := Cash.Proof.leaf ⟨1, 0, 0⟩ q205
                                                                   let q207 := p.L ^ 100000
                                                                   let q208 := Cash.Proof.pre (Real.log q207⁻¹) 1 Cash.Proof.eps
                                                                   let q209 := Cash.Proof.leaf ⟨0, 1, 0⟩ q208
                                                                   have q210 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q5 p.L)
                                                                   have q211 := Cash.Proof.preB p.L _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q212 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q211 rfl
                                                                   have q213 := Cash.Proof.preB p.L _ _ _ 2 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q214 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q213 rfl
                                                                   have q215 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q210 q212) (@Cash.Proof.normAtom ℝ q5 p.L) q214
                                                                   have q216 := Cash.Proof.preB p.L _ _ _ 3 3 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q217 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q216 rfl
                                                                   have q218 := Cash.Proof.preB p.L _ _ _ 6 6 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q219 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q218 rfl
                                                                   have q220 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q215 q217) q219
                                                                   have q221 := Cash.Proof.preB p.L _ _ _ 12 12 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q222 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q221 rfl
                                                                   have q223 := Cash.Proof.preB p.L _ _ _ 24 24 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q224 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q223 rfl
                                                                   have q225 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q220 q222) q224
                                                                   have q226 := Cash.Proof.preB p.L _ _ _ 48 48 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q227 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q226 rfl
                                                                   have q228 := Cash.Proof.preB p.L _ _ _ 96 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q229 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q228 rfl
                                                                   have q230 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q225 q227) (@Cash.Proof.normAtom ℝ q5 p.L) q229
                                                                   have q231 := Cash.Proof.preB p.L _ _ _ 97 97 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q232 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q231 rfl
                                                                   have q233 := Cash.Proof.preB p.L _ _ _ 194 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q234 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q233 rfl
                                                                   have q235 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q230 q232) (@Cash.Proof.normAtom ℝ q5 p.L) q234
                                                                   have q236 := Cash.Proof.preB p.L _ _ _ 195 195 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q237 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q236 rfl
                                                                   have q238 := Cash.Proof.preB p.L _ _ _ 390 390 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q239 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q238 rfl
                                                                   have q240 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q235 q237) q239
                                                                   have q241 := Cash.Proof.preB p.L _ _ _ 780 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q242 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q241 rfl
                                                                   have q243 := Cash.Proof.powSucc _ _ _ _ _ q240 (@Cash.Proof.normAtom ℝ q5 p.L) q242
                                                                   have q244 := Cash.Proof.preB p.L _ _ _ 781 781 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q245 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q244 rfl
                                                                   have q246 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q243 q245) q188
                                                                   have q247 := Cash.Proof.preB p.L _ _ _ 3124 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q248 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q247 rfl
                                                                   have q249 := Cash.Proof.powSucc _ _ _ _ _ q246 (@Cash.Proof.normAtom ℝ q5 p.L) q248
                                                                   have q250 := Cash.Proof.preB p.L _ _ _ 3125 3125 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q251 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q250 rfl
                                                                   have q252 := Cash.Proof.preB p.L _ _ _ 6250 6250 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q253 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q252 rfl
                                                                   have q254 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q249 q251) q253
                                                                   have q255 := Cash.Proof.preB p.L _ _ _ 12500 12500 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q256 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q255 rfl
                                                                   have q257 := Cash.Proof.preB p.L _ _ _ 25000 25000 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q258 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q257 rfl
                                                                   have q259 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q254 q256) q258
                                                                   have q260 := Cash.Proof.preB p.L _ _ _ 50000 50000 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q261 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q260 rfl
                                                                   let q262 := q207⁻¹
                                                                   have q263 := Cash.Proof.invOther _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q259 q261) (Cash.Proof.powDouble _ _ _ _ q259 q261) (@Cash.Proof.normAtom ℝ q5 q262)
                                                                   have q264 := Cash.L.linkGiven _ _ _ q263 (@Cash.Proof.normAtom ℝ q5 (Real.log q207⁻¹))
                                                                   have q265 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q266 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 ((Stage.e p).s)) q265 (@Cash.Proof.azr ℝ q5 q204)
                                                                   have q267 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q266 (And.left (Stage.s_rule p))
                                                                   let q268 := Cash.Proof.pre q262 1 Cash.Proof.eps
                                                                   have q269 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q268) (@Eq.refl Bool true)
                                                                   have q270 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (@Cash.Proof.normAtom ℝ q5 q262) q269
                                                                   have q271 := @Cash.Proof.cLeaf ℝ q5 q203 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q272 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 ((Stage.e p).s)) q271
                                                                   let q273 := Cash.Proof.leaf ⟨1, 0, 0⟩ q268
                                                                   have q274 := @Cash.Proof.ajs ℝ q5 q273 (Cash.Proof.leaf ⟨0, 1, 0⟩ q203)
                                                                   have q275 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 1 q207) q270) q272 q274
                                                                   have q276 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q275 (And.right (Stage.s_rule p))
                                                                   have q277 := @Cash.Proof.cLeaf ℝ q5 q203 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q278 := @Cash.Proof.cLeaf ℝ q5 q268 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q279 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q203) q273 q204 (Cash.Proof.leaf ⟨0, 1, 0⟩ q268) Cash.Proof.z Cash.Proof.z Cash.Proof.z q277 q278
                                                                     (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q280 := @Cash.Proof.cLeaf ℝ q5 q268 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q281 := @Cash.Proof.left1 ℝ _ q204 (Cash.Proof.leaf ⟨0, 1, 0⟩ q268) q273 Cash.Proof.z q204 q280 (@Cash.Proof.azr ℝ q5 q204)
                                                                   have q282 := @Cash.Proof.cLeaf ℝ q5 q208 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q283 := Cash.Proof.left1 _ _ _ _ _ q282 (@Cash.Proof.azr ℝ q5 q206)
                                                                   have q285 := fun (q202 : Cash.L.D (Cash.Proof.node q206 q209) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                                     (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q204) q264 q281 q283 1 _ 6 _ (Cash.L.packD _ _ q267) (@Cash.L.topD ℝ q5 q273) (Cash.L.negD _ _ 5 q279
                                                                     (Cash.L.packD _ _ q276)) q202 (@Eq.refl Bool true)
                                                                   have q286 := @Cash.Proof.cLeaf ℝ q5 q205 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q287 := Cash.Proof.both _ _ _ _ _ _ _ q286 q282 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   let q288 := Cash.Proof.leaf ⟨1, 0, 0⟩ q208
                                                                   have q289 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q205) q288) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q287 (Cash.L.refute _ _ q285))
                                                                   have q290 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q205) rfl
                                                                   have q291 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q208) rfl
                                                                   have q292 := Cash.Proof.mulL _ _ _ _ _ _ q290 q291 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q293 := Cash.Proof.hmul _ _ _ _ _ q289 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q292
                                                                   have q294 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q201 q293 (@Cash.Proof.both ℝ _ q198 q199 _ _ _ _ _ (@Cash.Proof.aj ℝ _ q198 _) (@Cash.Proof.aj ℝ _ q199 _)
                                                                     (@Cash.Proof.aj ℝ _ _ _))
                                                                   have q295 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q179 q184) q294 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q182 q183 _ _ _
                                                                     (@Cash.Proof.aj ℝ _ q183 _) (@Cash.Proof.aj ℝ _ q182 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                   let q297 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 38 Cash.Proof.eps)
                                                                   let q298 := Cash.Proof.pre (Cash.L.Lg q297) 1 Cash.Proof.eps
                                                                   let q299 := Cash.Proof.leaf ⟨1, 0, 0⟩ q298
                                                                   let q300 := Cash.Proof.node q64 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q155) q299)
                                                                   have q301 := Cash.Proof.preB q60 _ _ _ 38 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q302 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q301 rfl
                                                                   have q303 := @Cash.Proof.cLeaf ℝ q5 q298 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   let q304 := Cash.Proof.leaf ⟨1, 0, 0⟩ q155
                                                                   have q305 := Cash.Proof.left1 _ _ _ _ _ q303 (@Cash.Proof.azr ℝ q5 q304)
                                                                   have q306 := Cash.Proof.both _ _ _ _ _ _ _ q108 q305 (@Cash.Proof.azl ℝ q5 q304)
                                                                   have q307 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q297) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q62)
                                                                     (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q153) q302 (@Cash.Proof.ajs ℝ q5 q299 q64) q306
                                                                   have q310 := Cash.Proof.preB q60 _ _ _ 19 19 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q311 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q310 rfl
                                                                   let q313 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 19 Cash.Proof.eps)
                                                                   have q314 := Cash.Proof.preB q60 _ _ _ 18 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q315 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q314 rfl
                                                                   let q317 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 18 Cash.Proof.eps)
                                                                   have q318 := Cash.Proof.preB q60 _ _ _ 9 9 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q319 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q318 rfl
                                                                   let q321 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 9 Cash.Proof.eps)
                                                                   have q322 := Cash.Proof.preB q60 _ _ _ 8 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q323 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q322 rfl
                                                                   let q325 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 8 Cash.Proof.eps)
                                                                   have q326 := Cash.Proof.preB q60 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q327 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q326 rfl
                                                                   let q329 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 4 Cash.Proof.eps)
                                                                   have q330 := Cash.Proof.preB q60 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q331 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q330 rfl
                                                                   let q333 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 2 Cash.Proof.eps)
                                                                   have q334 := Cash.Proof.preB q60 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q335 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q334 rfl
                                                                   let q341 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 124 Cash.Proof.eps)
                                                                   let q343 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 62 Cash.Proof.eps)
                                                                   let q345 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 31 Cash.Proof.eps)
                                                                   let q347 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 30 Cash.Proof.eps)
                                                                   let q349 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 15 Cash.Proof.eps)
                                                                   let q351 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 14 Cash.Proof.eps)
                                                                   let q353 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 7 Cash.Proof.eps)
                                                                   let q355 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 6 Cash.Proof.eps)
                                                                   let q357 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 3 Cash.Proof.eps)
                                                                   let q361 : ℝ := Cash.Proof.pre (Nat.cast p.n) 1 Cash.Proof.eps
                                                                   let q362 := Cash.Proof.leaf ⟨1, 0, 0⟩ q361
                                                                   have q363 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                   have q364 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                                                   have q365 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                   have q366 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                                                   have q367 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                   have q368 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q369 := Cash.L.assemble _ _ _ _ _ _ q45 q45 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q367 q368
                                                                   have q370 := Cash.L.assemble _ _ _ _ _ _ q369 q369 (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) q365 q366
                                                                   have q371 := Cash.L.assemble _ _ _ _ _ _ q370 q45 (@Cash.Proof.hpos ℝ q5 (⟨16, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q363 q364
                                                                   have q372 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                   have q373 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                                                                   have q374 := Cash.L.assemble _ _ _ _ _ _ q371 q371 (@Cash.Proof.hpos ℝ q5 (⟨32, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨32, 0, 0⟩) rfl) q372 q373
                                                                   have q375 := Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                   have q376 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                                                                   have q377 := Cash.L.assemble _ _ _ _ _ _ q374 q374 (@Cash.Proof.hpos ℝ q5 (⟨1024, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨1024, 0, 0⟩) rfl) q375 q376
                                                                   have q378 := Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                   have q379 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                                                                   have q380 := Cash.L.assemble _ _ _ _ _ _ q377 q377 (@Cash.Proof.hpos ℝ q5 (⟨1048576, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨1048576, 0, 0⟩) rfl) q378 q379
                                                                   have q381 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                                                                   have q382 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ Cash.Proof.eps) q362 (Cash.Proof.leaf ⟨1099511627776, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q362 q381
                                                                     (@Cash.Proof.azl ℝ q5 q362)
                                                                   have q383 := @Cash.Proof.hpos ℝ q5 (⟨1099511627776, 0, 0⟩) rfl
                                                                   have q384 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                   have q385 := @Cash.Proof.hpos ℝ q5 (⟨1, 0, 1099511627775⟩) rfl
                                                                   have q386 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q5 2)
                                                                   have q387 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q386 q367) q365
                                                                   have q388 := Cash.Proof.powSucc _ _ _ _ _ q387 (@Cash.Proof.normNat ℝ q5 2) q363
                                                                   have q389 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q388 q372) q375
                                                                   have q390 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                                                                   have q391 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q389 q378) q390
                                                                   have q392 := @Cash.Proof.ajs ℝ q5 q362 (Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ Cash.Proof.eps)
                                                                   have q393 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast p.n)) q391 q392
                                                                   have q394 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q393 (Stage.lower p)
                                                                   have q395 := @Cash.Proof.cLeaf ℝ q5 q361 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q396 := Cash.Proof.both _ _ _ _ _ _ _ q381 q395 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q397 := Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                   have q398 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@Cash.Proof.epsR ℝ q5 q361) rfl
                                                                   have q399 := Cash.Proof.mulL _ _ _ _ _ _ q397 q398 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q400 := Cash.L.posScaleD _ _ _ 6 q385 q399 (Cash.L.negD _ _ 5 q396 (Cash.L.packD _ _ q394))
                                                                   have q401 := @Cash.Proof.cLeaf ℝ q5 q361 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                                                                   have q402 := Cash.Proof.both _ _ _ _ _ _ _ q17 q401 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q403 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                   have q404 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q361) rfl
                                                                   have q405 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ Cash.Proof.eps) q362
                                                                   have q406 := Cash.L.posScaleD _ _ _ 5 q383 (Cash.Proof.mulL _ _ _ _ _ _ q403 q404 q405) (Cash.L.negD _ _ _ q402 q400)
                                                                   have q407 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
                                                                   let q408 := Cash.Proof.pre (Cash.L.Lg q362) 1 Cash.Proof.eps
                                                                   let q409 := Cash.Proof.leaf ⟨1, 0, 0⟩ q408
                                                                   have q410 := Cash.Proof.left1 _ _ _ _ _ q407 (@Cash.Proof.azr ℝ q5 q409)
                                                                   let q411 := Cash.Proof.node q409 (Cash.Proof.leaf ⟨0, 40, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                   have q413 := fun (q360 : Cash.L.D q362 (nat_lit 6)) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q362) q380 q382 q410 _ _ _ _ q360
                                                                     (Cash.L.posScaleD _ _ _ 1 q383 q384 q16) q406 (@Cash.L.topD ℝ q5 q411) (@Eq.refl Bool true)
                                                                   have q414 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Stage.N p) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q415 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (Stage.N p)) q414
                                                                   have q416 := @Cash.Proof.aj ℝ q5 q362 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Stage.N p) 1 Cash.Proof.eps))
                                                                   have q417 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast p.n)) q415 q416
                                                                   have q418 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q417 (Stage.cast_N p)
                                                                   have q419 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Stage.N p) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q420 := @Cash.Proof.left1 ℝ _ q362 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Stage.N p) 1 Cash.Proof.eps)) q121 Cash.Proof.z q362 q419 (@Cash.Proof.azr ℝ q5 q362)
                                                                   have q421 := @Cash.Proof.cLeaf ℝ q5 q123 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q422 := Cash.Proof.left1 _ _ _ _ _ q421 (@Cash.Proof.azr ℝ q5 q409)
                                                                   let q423 := Cash.Proof.leaf ⟨0, 1, 0⟩ q123
                                                                   let q424 := Cash.Proof.node q409 q423
                                                                   have q426 := fun (q359 : Cash.L.D q121 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q362)
                                                                     (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q121) q420 q422 _ _ 4 _ (Cash.L.refute _ _ q413) q359 (Cash.L.packD _ _ q418) (@Cash.L.topD ℝ q5 q424) (@Eq.refl Bool true)
                                                                   have q428 := fun (q358 : Cash.L.D q122 6) => Cash.L.Product.conflict _ _ _ q70 _ _ _ (Cash.L.refute _ _ q426) (Cash.L.refute _ _ q426) q358 rfl
                                                                   have q430 := fun (q356 : Cash.L.D q357 6) => Cash.L.Product.conflict _ _ _ q72 _ _ _ (Cash.L.refute _ _ q428) (Cash.L.refute _ _ q426) q356 rfl
                                                                   have q432 := fun (q354 : Cash.L.D q355 6) => Cash.L.Product.conflict _ _ _ q75 _ _ _ (Cash.L.refute _ _ q430) (Cash.L.refute _ _ q430) q354 rfl
                                                                   have q434 := fun (q352 : Cash.L.D q353 6) => Cash.L.Product.conflict _ _ _ q77 _ _ _ (Cash.L.refute _ _ q432) (Cash.L.refute _ _ q426) q352 rfl
                                                                   have q436 := fun (q350 : Cash.L.D q351 6) => Cash.L.Product.conflict _ _ _ q80 _ _ _ (Cash.L.refute _ _ q434) (Cash.L.refute _ _ q434) q350 rfl
                                                                   have q438 := fun (q348 : Cash.L.D q349 6) => Cash.L.Product.conflict _ _ _ q82 _ _ _ (Cash.L.refute _ _ q436) (Cash.L.refute _ _ q426) q348 rfl
                                                                   have q440 := fun (q346 : Cash.L.D q347 6) => Cash.L.Product.conflict _ _ _ q85 _ _ _ (Cash.L.refute _ _ q438) (Cash.L.refute _ _ q438) q346 rfl
                                                                   have q442 := fun (q344 : Cash.L.D q345 6) => Cash.L.Product.conflict _ _ _ q87 _ _ _ (Cash.L.refute _ _ q440) (Cash.L.refute _ _ q426) q344 rfl
                                                                   have q444 := fun (q342 : Cash.L.D q343 6) => Cash.L.Product.conflict _ _ _ q90 _ _ _ (Cash.L.refute _ _ q442) (Cash.L.refute _ _ q442) q342 rfl
                                                                   have q446 := fun (q340 : Cash.L.D q341 6) => Cash.L.Product.conflict _ _ _ q92 _ _ _ (Cash.L.refute _ _ q444) (Cash.L.refute _ _ q444) q340 rfl
                                                                   have q448 := fun (q339 : Cash.L.D q135 6) => Cash.L.Product.conflict _ _ _ q95 _ _ _ (Cash.L.refute _ _ q446) (Cash.L.refute _ _ q426) q339 rfl
                                                                   have q450 := fun (q338 : Cash.L.D q136 6) => Cash.L.Product.conflict _ _ _ q98 _ _ _ (Cash.L.refute _ _ q448) (Cash.L.refute _ _ q448) q338 rfl
                                                                   have q452 := fun (q337 : Cash.L.D q65 6) => Cash.L.Product.conflict _ _ _ q100 _ _ _ (Cash.L.refute _ _ q450) (Cash.L.refute _ _ q450) q337 rfl
                                                                   have q454 := fun (q336 : Cash.L.D q62 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q65)
                                                                     (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q62) q107 (Cash.Proof.left0 _ _ _ _ _ q108 q109) _ _ 4 7 (Cash.L.refute _ _ q452) q336 (Cash.L.packD _ _ q105)
                                                                     (@Cash.L.negD ℝ _ q67 _ 7 q112 (@Cash.L.topD ℝ _ q67)) rfl
                                                                   have q456 := fun (q332 : Cash.L.D q333 6) => Cash.L.Product.conflict _ _ _ q335 _ _ _ (Cash.L.refute _ _ q454) (Cash.L.refute _ _ q454) q332 rfl
                                                                   have q458 := fun (q328 : Cash.L.D q329 6) => Cash.L.Product.conflict _ _ _ q331 _ _ _ (Cash.L.refute _ _ q456) (Cash.L.refute _ _ q456) q328 rfl
                                                                   have q460 := fun (q324 : Cash.L.D q325 6) => Cash.L.Product.conflict _ _ _ q327 _ _ _ (Cash.L.refute _ _ q458) (Cash.L.refute _ _ q458) q324 rfl
                                                                   have q462 := fun (q320 : Cash.L.D q321 6) => Cash.L.Product.conflict _ _ _ q323 _ _ _ (Cash.L.refute _ _ q460) (Cash.L.refute _ _ q454) q320 rfl
                                                                   have q464 := fun (q316 : Cash.L.D q317 6) => Cash.L.Product.conflict _ _ _ q319 _ _ _ (Cash.L.refute _ _ q462) (Cash.L.refute _ _ q462) q316 rfl
                                                                   have q466 := fun (q312 : Cash.L.D q313 6) => Cash.L.Product.conflict _ _ _ q315 _ _ _ (Cash.L.refute _ _ q464) (Cash.L.refute _ _ q454) q312 rfl
                                                                   have q468 := fun (q309 : Cash.L.D q297 6) => Cash.L.Product.conflict _ _ _ q311 _ _ _ (Cash.L.refute _ _ q466) (Cash.L.refute _ _ q466) q309 rfl
                                                                   have q470 := fun (q308 : Cash.L.D q153 6) => Cash.L.Product.conflict _ _ _ q302 _ _ _ (Cash.L.refute _ _ q468) (Cash.L.refute _ _ q454) q308 rfl
                                                                   have q471 := @Cash.L.weaken ℝ _ q153 1 3 rfl (Cash.L.refute _ _ q470)
                                                                   have q472 := @Cash.Proof.cLeaf ℝ q5 q155 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q473 := @Cash.Proof.cLeaf ℝ q5 q298 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q474 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q155) q299 q304 (Cash.Proof.leaf ⟨0, 1, 0⟩ q298) Cash.Proof.z Cash.Proof.z Cash.Proof.z q472 q473
                                                                     (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q475 := Cash.Proof.both _ _ _ _ _ _ _ q110 q474 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q477 := fun (q296 : Cash.L.D q300 3) => Cash.L.orClash _ _ _ _ q307 q471 (Cash.L.negD _ _ _ q475 q296)
                                                                   have q478 := @Cash.L.unpackD ℝ q5 q300 Cash.Proof.Kind.eq (Cash.L.refute _ _ q477)
                                                                   have q479 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 51199744, 0⟩) (⟨0, 51199744, 0⟩) (@Cash.Proof.epsR ℝ q5 q63) rfl
                                                                   have q480 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 51199744, 0⟩) (⟨51199744, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q155) rfl
                                                                   have q481 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 51199744, 0⟩) (⟨0, 51199744, 0⟩) (@Cash.Proof.epsR ℝ q5 q298) (@Eq.refl Bool true)
                                                                   let q482 := Cash.Proof.leaf ⟨51199744, 0, 0⟩ q155
                                                                   let q483 := Cash.Proof.leaf ⟨0, 51199744, 0⟩ q298
                                                                   have q484 := Cash.Proof.mulL _ _ _ _ _ _ q480 q481 (@Cash.Proof.aj ℝ q5 q482 q483)
                                                                   let q485 := Cash.Proof.leaf ⟨0, 51199744, 0⟩ q63
                                                                   have q486 := @Cash.Proof.aj ℝ q5 q485 (Cash.Proof.node q482 q483)
                                                                   have q487 := Cash.Proof.heqMul _ _ _ q478 (Cash.Proof.mulL _ _ _ _ _ _ q479 q484 q486)
                                                                   have q488 := Cash.Proof.preB q60 _ _ _ 312 312 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q489 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q488 rfl
                                                                   let q490 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 312 Cash.Proof.eps)
                                                                   let q491 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 624 Cash.Proof.eps)
                                                                   let q492 := Cash.Proof.pre (Cash.L.Lg q490) 1 Cash.Proof.eps
                                                                   have q493 := @Cash.Proof.aLeaf ℝ q5 q492 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q494 := @Cash.Proof.cLeaf ℝ q5 q492 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   let q495 := Cash.Proof.pre (Cash.L.Lg q491) 1 Cash.Proof.eps
                                                                   let q496 := Cash.Proof.leaf ⟨1, 0, 0⟩ q495
                                                                   have q497 := Cash.Proof.left1 _ _ _ _ _ q494 (@Cash.Proof.azr ℝ q5 q496)
                                                                   have q498 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q490) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q491) q489 q493 q497
                                                                   have q499 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3199984, 0, 0⟩) (⟨3199984, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q495) (@Eq.refl Bool true)
                                                                   have q500 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨3199984, 0, 0⟩) (⟨0, 6399968, 0⟩) (@Cash.Proof.epsR ℝ q5 q492) (@Eq.refl Bool true)
                                                                   let q501 := Cash.Proof.leaf ⟨3199984, 0, 0⟩ q495
                                                                   let q502 := Cash.Proof.leaf ⟨0, 6399968, 0⟩ q492
                                                                   have q503 := Cash.Proof.mulL _ _ _ _ _ _ q499 q500 (@Cash.Proof.aj ℝ q5 q501 q502)
                                                                   have q504 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q498)) q503
                                                                   let q505 := Cash.Proof.node q482 q501
                                                                   have q506 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q482 q501) (@Cash.Proof.aj ℝ q5 q505 q483)
                                                                   let q507 := Cash.Proof.node q505 q483
                                                                   have q508 := Cash.Proof.right0 _ _ _ _ _ q506 (@Cash.Proof.aj ℝ q5 q507 q502)
                                                                   have q509 := @Cash.Proof.aj ℝ q5 q485 (Cash.Proof.node q507 q502)
                                                                   have q510 := Cash.Proof.hadd _ _ _ _ _ q487 q504 (Cash.Proof.left1 _ _ _ _ _ q508 q509)
                                                                   let q512 := Cash.Proof.pre (Cash.L.Lg q353) 1 Cash.Proof.eps
                                                                   let q513 := Cash.Proof.leaf ⟨1, 0, 0⟩ q512
                                                                   let q514 := Cash.Proof.pre (Cash.L.Lg q355) 1 Cash.Proof.eps
                                                                   let q515 := Cash.Proof.node (Cash.Proof.node q513 (Cash.Proof.leaf ⟨0, 1, 0⟩ q514)) q423
                                                                   let q516 := Cash.Proof.leaf ⟨1, 0, 0⟩ q514
                                                                   let q517 := Cash.Proof.leaf ⟨1, 0, 0⟩ q123
                                                                   have q518 := @Cash.Proof.cLeaf ℝ q5 q514 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q519 := @Cash.Proof.left1 ℝ _ q513 (Cash.Proof.leaf ⟨0, 1, 0⟩ q514) q516 Cash.Proof.z q513 q518 (@Cash.Proof.azr ℝ q5 q513)
                                                                   have q520 := Cash.Proof.both _ _ _ _ _ _ _ q519 q421 (@Cash.Proof.azr ℝ q5 q513)
                                                                   have q521 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q355) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q121)
                                                                     (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q353) q77 (@Cash.Proof.aj ℝ q5 q516 q517) q520
                                                                   have q522 := @Cash.L.weaken ℝ _ q353 1 3 rfl (Cash.L.refute _ _ q434)
                                                                   have q523 := fun (q511 : Cash.L.D q515 3) => Cash.L.orClash _ _ _ _ q521 q522 q511
                                                                   have q524 := @Cash.L.unpackD ℝ q5 q515 Cash.Proof.Kind.eq (Cash.L.refute _ _ q523)
                                                                   have q525 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨127999360000, 0, 0⟩) (⟨0, 127999360000, 0⟩) (@Cash.Proof.epsR ℝ q5 q123) rfl
                                                                   have q526 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨127999360000, 0, 0⟩) (⟨127999360000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q512) (@Eq.refl Bool true)
                                                                   have q527 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨127999360000, 0, 0⟩) (⟨0, 127999360000, 0⟩) (@Cash.Proof.epsR ℝ q5 q514) (@Eq.refl Bool true)
                                                                   let q528 := Cash.Proof.leaf ⟨127999360000, 0, 0⟩ q512
                                                                   let q529 := Cash.Proof.leaf ⟨0, 127999360000, 0⟩ q514
                                                                   have q530 := Cash.Proof.mulL _ _ _ _ _ _ q526 q527 (@Cash.Proof.aj ℝ q5 q528 q529)
                                                                   let q531 := Cash.Proof.leaf ⟨0, 127999360000, 0⟩ q123
                                                                   have q532 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q528 q529) q531
                                                                   have q533 := Cash.Proof.heqMul _ _ _ q524 (Cash.Proof.mulL _ _ _ _ _ _ q530 q525 q532)
                                                                   let q534 := Cash.Proof.node q505 q528
                                                                   have q535 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q505 q528) (@Cash.Proof.aj ℝ q5 q534 q483)
                                                                   let q536 := Cash.Proof.node q534 q483
                                                                   have q537 := Cash.Proof.left0 _ _ _ _ _ q535 (@Cash.Proof.aj ℝ q5 q536 q502)
                                                                   let q538 := Cash.Proof.node q536 q502
                                                                   have q539 := Cash.Proof.left1 _ _ _ _ _ q537 (@Cash.Proof.aj ℝ q5 q485 q538)
                                                                   let q540 := Cash.Proof.node q485 q538
                                                                   have q541 := Cash.Proof.right0 _ _ _ _ _ q539 (@Cash.Proof.aj ℝ q5 q540 q529)
                                                                   have q542 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q540 q529) q531
                                                                   have q543 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q510 q533 (Cash.Proof.right0 _ _ _ _ _ q541 q542)
                                                                   let q544 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.L 48 Cash.Proof.eps)
                                                                   let q545 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.L 96 Cash.Proof.eps)
                                                                   let q546 := Cash.Proof.pre (Cash.L.Lg q544) 1 Cash.Proof.eps
                                                                   have q547 := @Cash.Proof.aLeaf ℝ q5 q546 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q548 := @Cash.Proof.cLeaf ℝ q5 q546 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   let q549 := Cash.Proof.pre (Cash.L.Lg q545) 1 Cash.Proof.eps
                                                                   let q550 := Cash.Proof.leaf ⟨1, 0, 0⟩ q549
                                                                   have q551 := Cash.Proof.left1 _ _ _ _ _ q548 (@Cash.Proof.azr ℝ q5 q550)
                                                                   have q552 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q544) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q545) q227 q547 q551
                                                                   have q553 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2048, 0, 0⟩) (⟨2048, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q549) (@Eq.refl Bool true)
                                                                   have q554 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2048, 0, 0⟩) (⟨0, 4096, 0⟩) (@Cash.Proof.epsR ℝ q5 q546) (@Eq.refl Bool true)
                                                                   let q555 := Cash.Proof.leaf ⟨2048, 0, 0⟩ q549
                                                                   let q556 := Cash.Proof.leaf ⟨0, 4096, 0⟩ q546
                                                                   have q557 := Cash.Proof.mulL _ _ _ _ _ _ q553 q554 (@Cash.Proof.aj ℝ q5 q555 q556)
                                                                   have q558 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q552)) q557
                                                                   let q559 := Cash.Proof.node q534 q555
                                                                   have q560 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q534 q555) (@Cash.Proof.aj ℝ q5 q559 q483)
                                                                   let q561 := Cash.Proof.node q559 q483
                                                                   have q562 := Cash.Proof.left0 _ _ _ _ _ q560 (@Cash.Proof.aj ℝ q5 q561 q502)
                                                                   let q563 := Cash.Proof.node q561 q502
                                                                   have q564 := Cash.Proof.left1 _ _ _ _ _ q562 (@Cash.Proof.aj ℝ q5 q485 q563)
                                                                   let q565 := Cash.Proof.node q485 q563
                                                                   let q566 := Cash.Proof.node q529 q556
                                                                   have q567 := Cash.Proof.both _ _ _ _ _ _ _ q564 (@Cash.Proof.aj ℝ q5 q529 q556) (@Cash.Proof.aj ℝ q5 q565 q566)
                                                                   have q568 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q565 q566) q531
                                                                   have q569 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q543 q558 (Cash.Proof.left0 _ _ _ _ _ q567 q568)
                                                                   let q570 := Cash.Proof.pre (Cash.L.Lg q313) 1 Cash.Proof.eps
                                                                   have q571 := @Cash.Proof.aLeaf ℝ q5 q570 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q572 := @Cash.Proof.cLeaf ℝ q5 q570 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q573 := @Cash.Proof.left1 ℝ _ q299 (Cash.Proof.leaf ⟨0, 2, 0⟩ q570) (Cash.Proof.leaf ⟨2, 0, 0⟩ q570) Cash.Proof.z q299 q572 (@Cash.Proof.azr ℝ q5 q299)
                                                                   have q574 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q313) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q297) q311 q571 q573
                                                                   have q575 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨51199744, 0, 0⟩) (⟨51199744, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q298) rfl
                                                                   have q576 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨51199744, 0, 0⟩) (⟨0, 102399488, 0⟩) (@Cash.Proof.epsR ℝ q5 q570) (@Eq.refl Bool true)
                                                                   let q577 := Cash.Proof.leaf ⟨0, 102399488, 0⟩ q570
                                                                   have q578 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨51199744, 0, 0⟩ q298) q577
                                                                   have q579 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q574)) (Cash.Proof.mulL _ _ _ _ _ _ q575 q576 q578)
                                                                   let q580 := Cash.Proof.pre (Cash.L.Lg q349) 1 Cash.Proof.eps
                                                                   have q581 := @Cash.Proof.aLeaf ℝ q5 q580 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q582 := @Cash.Proof.cLeaf ℝ q5 q580 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   let q583 := Cash.Proof.pre (Cash.L.Lg q347) 1 Cash.Proof.eps
                                                                   let q584 := Cash.Proof.leaf ⟨1, 0, 0⟩ q583
                                                                   have q585 := Cash.Proof.left1 _ _ _ _ _ q582 (@Cash.Proof.azr ℝ q5 q584)
                                                                   have q586 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q349) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q347) q85 q581 q585
                                                                   have q587 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨31999840000, 0, 0⟩) (⟨31999840000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q583) (@Eq.refl Bool true)
                                                                   have q588 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨31999840000, 0, 0⟩) (⟨0, 63999680000, 0⟩) (@Cash.Proof.epsR ℝ q5 q580) (@Eq.refl Bool true)
                                                                   let q589 := Cash.Proof.leaf ⟨31999840000, 0, 0⟩ q583
                                                                   let q590 := Cash.Proof.leaf ⟨0, 63999680000, 0⟩ q580
                                                                   have q591 := Cash.Proof.mulL _ _ _ _ _ _ q587 q588 (@Cash.Proof.aj ℝ q5 q589 q590)
                                                                   have q592 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q586)) q591
                                                                   have q593 := Cash.Proof.hadd _ _ _ _ _ q579 q592 (@Cash.Proof.both ℝ _ _ q577 q589 q590 _ _ _ (@Cash.Proof.aj ℝ _ _ q589) (@Cash.Proof.ajs ℝ _ q577 q590)
                                                                     (@Cash.Proof.aj ℝ _ _ _))
                                                                   have q594 := @Cash.Proof.cLeaf ℝ q5 q298 (⟨0, 51199744, 0⟩) (⟨51199744, 0, 0⟩) rfl
                                                                   have q595 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨51199744, 0, 0⟩ q298) q589 q483 Cash.Proof.z q589 q594 (@Cash.Proof.azl ℝ q5 q589)
                                                                   have q596 := Cash.Proof.left1 _ _ _ _ _ q595 (@Cash.Proof.aj ℝ q5 q559 q589)
                                                                   let q597 := Cash.Proof.node q559 q589
                                                                   have q598 := Cash.Proof.left0 _ _ _ _ _ q596 (@Cash.Proof.aj ℝ q5 q597 q502)
                                                                   let q599 := Cash.Proof.node q597 q502
                                                                   have q600 := Cash.Proof.left1 _ _ _ _ _ q598 (@Cash.Proof.aj ℝ q5 q485 q599)
                                                                   let q601 := Cash.Proof.node q590 q529
                                                                   let q602 := Cash.Proof.node q556 q577
                                                                   have q603 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q529 q590) (@Cash.Proof.aj ℝ q5 q556 q577) (@Cash.Proof.aj ℝ q5 q601 q602)
                                                                   let q604 := Cash.Proof.node q485 q599
                                                                   let q605 := Cash.Proof.node q601 q602
                                                                   have q606 := Cash.Proof.both _ _ _ _ _ _ _ q600 q603 (@Cash.Proof.aj ℝ q5 q604 q605)
                                                                   have q607 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q604 q605) q531
                                                                   have q608 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q569 q593 (Cash.Proof.left0 _ _ _ _ _ q606 q607)
                                                                   let q609 := Cash.Proof.node q198 (Cash.Proof.leaf ⟨0, 2, 0⟩ q205)
                                                                   let q610 := Cash.Proof.node q183 q609
                                                                   let q611 := Cash.Proof.node q610 q597
                                                                   have q612 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q610 q597) (@Cash.Proof.aj ℝ q5 q611 q502)
                                                                   let q613 := Cash.Proof.node q485 q182
                                                                   let q614 := Cash.Proof.node q611 q502
                                                                   have q615 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q182 q485) q612 (@Cash.Proof.aj ℝ q5 q613 q614)
                                                                   let q616 := Cash.Proof.node q613 q614
                                                                   have q617 := Cash.Proof.right0 _ _ _ _ _ q615 (@Cash.Proof.aj ℝ q5 q616 q605)
                                                                   let q618 := Cash.Proof.node q199 (Cash.Proof.leaf ⟨2, 0, 0⟩ q208)
                                                                   have q619 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q616 q605) (Cash.Proof.node q531 q618)
                                                                   have q620 := Cash.Proof.both _ _ _ _ _ _ _ q617 (@Cash.Proof.ajs ℝ q5 q618 q531) q619
                                                                   have q621 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q295 q608 q620
                                                                   let q622 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.L 12500 Cash.Proof.eps)
                                                                   let q623 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.L 25000 Cash.Proof.eps)
                                                                   let q624 := Cash.Proof.pre (Cash.L.Lg q622) 1 Cash.Proof.eps
                                                                   have q625 := @Cash.Proof.aLeaf ℝ q5 q624 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q626 := @Cash.Proof.cLeaf ℝ q5 q624 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   let q627 := Cash.Proof.pre (Cash.L.Lg q623) 1 Cash.Proof.eps
                                                                   let q628 := Cash.Proof.leaf ⟨1, 0, 0⟩ q627
                                                                   have q629 := Cash.Proof.left1 _ _ _ _ _ q626 (@Cash.Proof.azr ℝ q5 q628)
                                                                   have q630 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q622) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q623) q256 q625 q629
                                                                   have q631 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q627) (@Eq.refl Bool true)
                                                                   have q632 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q5 q624) (@Eq.refl Bool true)
                                                                   let q633 := Cash.Proof.leaf ⟨8, 0, 0⟩ q627
                                                                   let q634 := Cash.Proof.leaf ⟨0, 16, 0⟩ q624
                                                                   have q635 := Cash.Proof.mulL _ _ _ _ _ _ q631 q632 (@Cash.Proof.aj ℝ q5 q633 q634)
                                                                   have q636 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q630)) q635
                                                                   have q637 := Cash.Proof.preB q60 _ _ _ 156 156 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q638 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q637 rfl
                                                                   let q639 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 156 Cash.Proof.eps)
                                                                   let q640 := Cash.Proof.pre (Cash.L.Lg q639) 1 Cash.Proof.eps
                                                                   have q641 := @Cash.Proof.aLeaf ℝ q5 q640 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q642 := @Cash.Proof.cLeaf ℝ q5 q640 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q643 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q492)
                                                                   have q644 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q639) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q490) q638 q641
                                                                     (Cash.Proof.left1 _ _ _ _ _ q642 q643)
                                                                   have q645 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6399968, 0, 0⟩) (⟨6399968, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q492) rfl
                                                                   have q646 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨6399968, 0, 0⟩) (⟨0, 12799936, 0⟩) (@Cash.Proof.epsR ℝ q5 q640) (@Eq.refl Bool true)
                                                                   let q647 := Cash.Proof.leaf ⟨6399968, 0, 0⟩ q492
                                                                   let q648 := Cash.Proof.leaf ⟨0, 12799936, 0⟩ q640
                                                                   have q649 := Cash.Proof.mulL _ _ _ _ _ _ q645 q646 (@Cash.Proof.aj ℝ q5 q647 q648)
                                                                   have q650 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q644)) q649
                                                                   have q651 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.L 2 Cash.Proof.eps))
                                                                   have q652 := @Cash.Proof.aLeaf ℝ q5 q11 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q653 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   let q654 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.L 2 Cash.Proof.eps))) 1 Cash.Proof.eps
                                                                   let q655 := Cash.Proof.leaf ⟨1, 0, 0⟩ q654
                                                                   have q656 := Cash.Proof.left1 _ _ _ _ _ q653 (@Cash.Proof.azr ℝ q5 q655)
                                                                   have q657 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q10) q651 q212 q652 q656
                                                                   have q658 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨65536, 0, 0⟩) (⟨65536, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q654) (@Eq.refl Bool true)
                                                                   have q659 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨65536, 0, 0⟩) (⟨0, 131072, 0⟩) (@Cash.Proof.epsR ℝ q5 q11) rfl
                                                                   let q660 := Cash.Proof.leaf ⟨65536, 0, 0⟩ q654
                                                                   let q661 := Cash.Proof.leaf ⟨0, 131072, 0⟩ q11
                                                                   have q662 := Cash.Proof.mulL _ _ _ _ _ _ q658 q659 (@Cash.Proof.aj ℝ q5 q660 q661)
                                                                   have q663 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q657)) q662
                                                                   have q664 := Cash.Proof.hadd _ _ _ _ _ q650 q663 (@Cash.Proof.both ℝ _ q647 q648 q660 q661 _ _ _ (@Cash.Proof.aj ℝ _ q647 q660) (@Cash.Proof.aj ℝ _ q648 q661)
                                                                     (@Cash.Proof.aj ℝ _ _ _))
                                                                   let q665 := Cash.Proof.pre (Cash.L.Lg q333) 1 Cash.Proof.eps
                                                                   have q666 := @Cash.Proof.aLeaf ℝ q5 q665 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q667 := @Cash.Proof.cLeaf ℝ q5 q665 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   let q668 := Cash.Proof.pre (Cash.L.Lg q329) 1 Cash.Proof.eps
                                                                   let q669 := Cash.Proof.leaf ⟨1, 0, 0⟩ q668
                                                                   have q670 := Cash.Proof.left1 _ _ _ _ _ q667 (@Cash.Proof.azr ℝ q5 q669)
                                                                   have q671 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q333) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q329) q331 q666 q670
                                                                   have q672 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨409597952, 0, 0⟩) (⟨409597952, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q668) (@Eq.refl Bool true)
                                                                   have q673 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨409597952, 0, 0⟩) (⟨0, 819195904, 0⟩) (@Cash.Proof.epsR ℝ q5 q665) (@Eq.refl Bool true)
                                                                   let q674 := Cash.Proof.leaf ⟨409597952, 0, 0⟩ q668
                                                                   let q675 := Cash.Proof.leaf ⟨0, 819195904, 0⟩ q665
                                                                   have q676 := Cash.Proof.mulL _ _ _ _ _ _ q672 q673 (@Cash.Proof.aj ℝ q5 q674 q675)
                                                                   have q677 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q671)) q676
                                                                   have q678 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q664 q677 (@Cash.Proof.both ℝ _ _ _ q674 q675 _ _ _ (@Cash.Proof.aj ℝ _ _ q674)
                                                                     (@Cash.Proof.left1 ℝ _ q648 q661 q675 _ _ (@Cash.Proof.aj ℝ _ q661 q675) (@Cash.Proof.aj ℝ _ q648 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                   let q679 := Cash.Proof.node (Cash.Proof.node q647 q660) q674
                                                                   let q680 := Cash.Proof.node q675 q634
                                                                   have q681 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q634 q675) (@Cash.Proof.aj ℝ q5 q661 q680)
                                                                   let q682 := Cash.Proof.node q661 q680
                                                                   have q683 := Cash.Proof.right1 _ _ _ _ _ q681 (@Cash.Proof.aj ℝ q5 q648 q682)
                                                                   have q684 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q633 q679) (Cash.Proof.node q648 q682)
                                                                   have q685 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q633 q679) q683 q684
                                                                   have q686 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q636 q678 q685
                                                                   have q687 := @Cash.Proof.cLeaf ℝ q5 q492 (⟨0, 6399968, 0⟩) (⟨6399968, 0, 0⟩) rfl
                                                                   have q688 := @Cash.Proof.right0 ℝ _ q647 q660 q502 Cash.Proof.z q660 q687 (@Cash.Proof.azl ℝ q5 q660)
                                                                   let q689 := Cash.Proof.node q660 q674
                                                                   have q690 := @Cash.Proof.right0 ℝ _ (Cash.Proof.node q647 q660) q674 q502 q660 q689 q688 (@Cash.Proof.aj ℝ q5 q660 q674)
                                                                   have q691 := Cash.Proof.right1 _ _ _ _ _ q690 (@Cash.Proof.aj ℝ q5 q633 q689)
                                                                   let q692 := Cash.Proof.node q633 q689
                                                                   have q693 := Cash.Proof.left1 _ _ _ _ _ q691 (@Cash.Proof.aj ℝ q5 q611 q692)
                                                                   let q694 := Cash.Proof.node q611 q692
                                                                   have q695 := Cash.Proof.left1 _ _ _ _ _ q693 (@Cash.Proof.aj ℝ q5 q613 q694)
                                                                   let q696 := Cash.Proof.node q613 q694
                                                                   have q697 := Cash.Proof.left0 _ _ _ _ _ q695 (@Cash.Proof.aj ℝ q5 q696 q605)
                                                                   let q698 := Cash.Proof.node q648 q618
                                                                   have q699 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q618 q648) (@Cash.Proof.aj ℝ q5 q531 q698)
                                                                   let q700 := Cash.Proof.node q531 q698
                                                                   have q701 := Cash.Proof.right0 _ _ _ _ _ q699 (@Cash.Proof.aj ℝ q5 q700 q682)
                                                                   have q702 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q696 q605) (Cash.Proof.node q700 q682)
                                                                   have q703 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q621 q686 (Cash.Proof.both _ _ _ _ _ _ _ q697 q701 q702)
                                                                   have q704 := @Cash.Proof.aLeaf ℝ q5 q63 (⟨1999990000, 0, 0⟩) (⟨0, 51199744, 0⟩) (⟨1948790256, 0, 0⟩) rfl
                                                                   let q705 := Cash.Proof.leaf ⟨1948790256, 0, 0⟩ q63
                                                                   have q706 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨96090123561662364310699632879, 0, 49999999⟩ Cash.Proof.eps) q705
                                                                   have q707 := @Cash.Proof.cLeaf ℝ q5 q140 (⟨3999980000, 0, 0⟩) (⟨0, 3999980000, 0⟩) rfl
                                                                   have q708 := @Cash.Proof.left1 ℝ _ q132 (Cash.Proof.leaf ⟨3999980000, 0, 0⟩ q140) q182 Cash.Proof.z q132 q707 (@Cash.Proof.azr ℝ q5 q132)
                                                                   let q709 := Cash.Proof.node (Cash.Proof.leaf ⟨96090123561662364310699632879, 0, 49999999⟩ Cash.Proof.eps) q705
                                                                   have q710 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q704 q706) q708 (@Cash.Proof.aj ℝ q5 q709 q132)
                                                                   let q711 := Cash.Proof.node q709 q132
                                                                   have q712 := Cash.Proof.left0 _ _ _ _ _ q710 (@Cash.Proof.aj ℝ q5 q711 q164)
                                                                   have q713 := @Cash.Proof.cLeaf ℝ q5 q155 (⟨0, 51199744, 0⟩) (⟨51199744, 0, 0⟩) rfl
                                                                   have q714 := @Cash.Proof.right0 ℝ _ q482 q501 (Cash.Proof.leaf ⟨0, 51199744, 0⟩ q155) Cash.Proof.z q501 q713 (@Cash.Proof.azl ℝ q5 q501)
                                                                   have q715 := Cash.Proof.right0 _ _ _ _ _ q714 (@Cash.Proof.aj ℝ q5 q501 q528)
                                                                   let q716 := Cash.Proof.node q501 q528
                                                                   have q717 := Cash.Proof.right0 _ _ _ _ _ q715 (@Cash.Proof.aj ℝ q5 q716 q555)
                                                                   let q718 := Cash.Proof.node q716 q555
                                                                   have q719 := Cash.Proof.right0 _ _ _ _ _ q717 (@Cash.Proof.aj ℝ q5 q718 q589)
                                                                   have q720 := @Cash.Proof.cLeaf ℝ q5 q66 (⟨0, 1999990000, 0⟩) (⟨1999990000, 0, 0⟩) rfl
                                                                   have q721 := @Cash.Proof.right0 ℝ _ q183 q609 (Cash.Proof.leaf ⟨0, 1999990000, 0⟩ q66) Cash.Proof.z q609 q720 (@Cash.Proof.azl ℝ q5 q609)
                                                                   let q722 := Cash.Proof.node q718 q589
                                                                   have q723 := Cash.Proof.both _ _ _ _ _ _ _ q721 q719 (@Cash.Proof.aj ℝ q5 q609 q722)
                                                                   let q724 := Cash.Proof.node q609 q722
                                                                   have q725 := Cash.Proof.right0 _ _ _ _ _ q723 (@Cash.Proof.aj ℝ q5 q724 q692)
                                                                   have q726 := Cash.Proof.both _ _ _ _ _ _ _ q712 q725 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q727 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.node q711 q164) (Cash.Proof.node q724 q692)) q605
                                                                   have q728 := @Cash.Proof.aLeaf ℝ q5 q123 (⟨0, 511997440000, 0⟩) (⟨0, 127999360000, 0⟩) (⟨0, 639996800000, 0⟩) rfl
                                                                   let q729 := Cash.Proof.node q146 q648
                                                                   have q730 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q146 q648) (@Cash.Proof.aj ℝ q5 q729 q618)
                                                                   let q731 := Cash.Proof.leaf ⟨0, 639996800000, 0⟩ q123
                                                                   let q732 := Cash.Proof.node q729 q618
                                                                   have q733 := Cash.Proof.both _ _ _ _ _ _ _ q728 q730 (@Cash.Proof.aj ℝ q5 q731 q732)
                                                                   have q734 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 2772574857056330685282, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q680
                                                                   let q735 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2772574857056330685282, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q680
                                                                   have q736 := Cash.Proof.right1 _ _ _ _ _ q734 (@Cash.Proof.aj ℝ q5 q661 q735)
                                                                   have q737 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q731 q732) (Cash.Proof.node q661 q735)
                                                                   have q738 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q726 q727) (Cash.Proof.both _ _ _ _ _ _ _ q733 q736 q737) (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q739 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q167 q703 q738
                                                                   let q741 := Cash.Proof.leaf ⟨1, 0, 0⟩ q580
                                                                   let q742 := Cash.Proof.pre (Cash.L.Lg q351) 1 Cash.Proof.eps
                                                                   let q743 := Cash.Proof.node q741 (Cash.Proof.node q423 (Cash.Proof.leaf ⟨0, 1, 0⟩ q742))
                                                                   let q744 := Cash.Proof.leaf ⟨1, 0, 0⟩ q742
                                                                   have q745 := @Cash.Proof.cLeaf ℝ q5 q742 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q746 := Cash.Proof.both _ _ _ _ _ _ _ q421 q745 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q747 := Cash.Proof.left1 _ _ _ _ _ q746 (@Cash.Proof.azr ℝ q5 q741)
                                                                   have q748 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q351) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q121)
                                                                     (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q349) q82 (@Cash.Proof.ajs ℝ q5 q744 q517) q747
                                                                   have q749 := @Cash.L.weaken ℝ _ q349 1 3 rfl (Cash.L.refute _ _ q438)
                                                                   have q750 := fun (q740 : Cash.L.D q743 3) => Cash.L.orClash _ _ _ _ q748 q749 q740
                                                                   have q751 := @Cash.L.unpackD ℝ q5 q743 Cash.Proof.Kind.eq (Cash.L.refute _ _ q750)
                                                                   have q752 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨63999680000, 0, 0⟩) (⟨63999680000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q580) rfl
                                                                   have q753 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨63999680000, 0, 0⟩) (⟨0, 63999680000, 0⟩) (@Cash.Proof.epsR ℝ q5 q123) rfl
                                                                   have q754 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨63999680000, 0, 0⟩) (⟨0, 63999680000, 0⟩) (@Cash.Proof.epsR ℝ q5 q742) rfl
                                                                   have q755 := Cash.Proof.mulL _ _ _ _ _ _ q753 q754 (@Cash.Proof.aj ℝ _ _ _)
                                                                   let q756 := Cash.Proof.leaf ⟨63999680000, 0, 0⟩ q580
                                                                   let q757 := Cash.Proof.leaf ⟨0, 63999680000, 0⟩ q123
                                                                   let q758 := Cash.Proof.leaf ⟨0, 63999680000, 0⟩ q742
                                                                   have q759 := @Cash.Proof.aj ℝ q5 q756 (Cash.Proof.node q757 q758)
                                                                   have q760 := Cash.Proof.heqMul _ _ _ q751 (Cash.Proof.mulL _ _ _ _ _ _ q752 q755 q759)
                                                                   let q762 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.L 195 Cash.Proof.eps)
                                                                   let q763 := Cash.Proof.pre (Cash.L.Lg q762) 1 Cash.Proof.eps
                                                                   let q764 := Cash.Proof.leaf ⟨1, 0, 0⟩ q763
                                                                   let q765 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.L 194 Cash.Proof.eps)
                                                                   let q766 := Cash.Proof.pre (Cash.L.Lg q765) 1 Cash.Proof.eps
                                                                   let q767 := Cash.Proof.node q764 (Cash.Proof.node q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q766))
                                                                   let q768 := Cash.Proof.leaf ⟨1, 0, 0⟩ q766
                                                                   have q769 := @Cash.Proof.cLeaf ℝ q5 q766 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q770 := Cash.Proof.both _ _ _ _ _ _ _ q38 q769 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q771 := Cash.Proof.left1 _ _ _ _ _ q770 (@Cash.Proof.azr ℝ q5 q764)
                                                                   have q772 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q765) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q10)
                                                                     (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q762) q234 (@Cash.Proof.ajs ℝ q5 q768 q35) q771
                                                                   let q775 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.L 390 Cash.Proof.eps)
                                                                   let q777 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.L 780 Cash.Proof.eps)
                                                                   let q779 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.L 781 Cash.Proof.eps)
                                                                   let q783 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.L 3125 Cash.Proof.eps)
                                                                   let q785 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.L 6250 Cash.Proof.eps)
                                                                   let q789 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.L 50000 Cash.Proof.eps)
                                                                   have q791 := And.left (And.right (@Cash.Rules.inv_rule ℝ q5 q207))
                                                                   have q796 := fun (q794 : Cash.L.D q273 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q204) q264 q281 q283 1 _ 6 _
                                                                     (Cash.L.packD _ _ q267) q794 (Cash.L.negD _ _ 5 q279 (Cash.L.packD _ _ q276)) (@Cash.L.topD ℝ _ _) rfl
                                                                   have q798 := fun (q792 : q262 ≤ 0) => have q793 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q262 _ _ _ (@Cash.Proof.normZero ℝ q5)
                                                                     (@Cash.Proof.normNeg ℝ _ q262 q273 _ (@Cash.Proof.normAtom ℝ q5 q262) q278) (@Cash.Proof.azl ℝ _ _)) q792 :); have q797 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q793)
                                                                     (Cash.L.negD _ _ _ q278 (Cash.L.refute _ _ q796)) :); (Cash.L.botD _ q797 :)
                                                                   have q800 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q801 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.L 100000 Cash.Proof.eps))
                                                                   have q802 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q259 q261) q800 q801
                                                                   have q806 := fun (q790 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.L 100000 Cash.Proof.eps)) 6) => have q805 := (fun (q799 : 0 < q207) =>
                                                                     have q803 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q802 q799 :); have q804 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q803) q790 :); (Cash.L.botD _ q804 :) :);
                                                                     (Or.elim q791 q798 q805 :)
                                                                   have q808 := fun (q788 : Cash.L.D q789 6) => Cash.L.Product.conflict _ _ _ q261 _ 5 _ q788 (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q258)) (Cash.L.refute _ _ q806) rfl
                                                                   have q810 := fun (q787 : Cash.L.D q623 6) => Cash.L.Product.conflict _ _ _ q258 _ 5 _ q787 (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q256)) (Cash.L.refute _ _ q808) rfl
                                                                   have q812 := fun (q786 : Cash.L.D q622 6) => Cash.L.Product.conflict _ _ _ q256 _ 5 _ q786 (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q253)) (Cash.L.refute _ _ q810) rfl
                                                                   have q814 := fun (q784 : Cash.L.D q785 6) => Cash.L.Product.conflict _ _ _ q253 _ 5 _ q784 (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q251)) (Cash.L.refute _ _ q812) rfl
                                                                   have q816 := fun (q782 : Cash.L.D q783 4) => Cash.L.Product.conflict _ _ _ q251 _ _ _ q782 (@Cash.L.topD ℝ q5 q783) (Cash.L.refute _ _ q814) rfl
                                                                   have q818 := fun (q781 : Cash.L.D q186 4) => Cash.L.Product.conflict _ _ _ q248 _ _ _ q781 (@Cash.L.topD ℝ q5 q10) (Cash.L.refute _ _ q816) rfl
                                                                   have q819 := Cash.L.intersect _ _ 5 (Cash.L.refute _ _ q818) (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q188))
                                                                   have q821 := fun (q780 : Cash.L.D q185 6) => Cash.L.Product.conflict _ _ _ q188 _ 5 _ q780 (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q245)) q819 rfl
                                                                   have q823 := fun (q778 : Cash.L.D q779 4) => Cash.L.Product.conflict _ _ _ q245 _ _ _ q778 (@Cash.L.topD ℝ q5 q779) (Cash.L.refute _ _ q821) rfl
                                                                   have q825 := fun (q776 : Cash.L.D q777 4) => Cash.L.Product.conflict _ _ _ q242 _ _ _ q776 (@Cash.L.topD ℝ q5 q10) (Cash.L.refute _ _ q823) rfl
                                                                   have q826 := Cash.L.intersect _ _ 5 (Cash.L.refute _ _ q825) (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q239))
                                                                   have q828 := fun (q774 : Cash.L.D q775 6) => Cash.L.Product.conflict _ _ _ q239 _ 5 _ q774 (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q237)) q826 rfl
                                                                   have q830 := fun (q773 : Cash.L.D q762 4) => Cash.L.Product.conflict _ _ _ q237 _ _ _ q773 (@Cash.L.topD ℝ q5 q762) (Cash.L.refute _ _ q828) rfl
                                                                   have q832 := fun (q761 : Cash.L.D q767 3) => Cash.L.orClash _ _ _ _ q772 (Cash.L.refute _ _ q830) q761
                                                                   have q833 := @Cash.L.unpackD ℝ q5 q767 Cash.Proof.Kind.eq (Cash.L.refute _ _ q832)
                                                                   have q834 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q763) (@Eq.refl Bool true)
                                                                   have q835 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q5 q11) rfl
                                                                   have q836 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q5 q766) rfl
                                                                   have q837 := Cash.Proof.mulL _ _ _ _ _ _ q835 q836 (@Cash.Proof.aj ℝ _ _ _)
                                                                   let q838 := Cash.Proof.leaf ⟨1024, 0, 0⟩ q763
                                                                   let q839 := Cash.Proof.leaf ⟨0, 1024, 0⟩ q11
                                                                   let q840 := Cash.Proof.leaf ⟨0, 1024, 0⟩ q766
                                                                   have q841 := @Cash.Proof.aj ℝ q5 q838 (Cash.Proof.node q839 q840)
                                                                   have q842 := Cash.Proof.heqMul _ _ _ q833 (Cash.Proof.mulL _ _ _ _ _ _ q834 q837 q841)
                                                                   let q843 := Cash.Proof.node q840 q758
                                                                   have q844 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q758 q840) (@Cash.Proof.aj ℝ q5 q839 q843)
                                                                   let q845 := Cash.Proof.node q839 q843
                                                                   have q846 := Cash.Proof.left1 _ _ _ _ _ q844 (@Cash.Proof.aj ℝ q5 q757 q845)
                                                                   let q847 := Cash.Proof.node q756 q838
                                                                   have q848 := @Cash.Proof.aj ℝ q5 q847 (Cash.Proof.node q757 q845)
                                                                   have q849 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q756 q838) q846 q848
                                                                   have q850 := Cash.L.linkGiven _ _ _ (Cash.Proof.powDouble _ _ _ _ q259 q261) (@Cash.Proof.normAtom ℝ q5 (Real.log q207))
                                                                   let q851 := Cash.Proof.pre (Cash.L.Lg q789) 1 Cash.Proof.eps
                                                                   have q852 := @Cash.Proof.aLeaf ℝ q5 q851 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q853 := @Cash.Proof.cLeaf ℝ q5 q851 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   let q854 := Cash.Proof.pre (Real.log q207) 1 Cash.Proof.eps
                                                                   let q855 := Cash.Proof.leaf ⟨1, 0, 0⟩ q854
                                                                   have q856 := Cash.Proof.left1 _ _ _ _ _ q853 (@Cash.Proof.azr ℝ q5 q855)
                                                                   have q857 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q789) q850 q261 q852 q856
                                                                   have q858 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q854) (@Eq.refl Bool true)
                                                                   have q859 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q5 q851) (@Eq.refl Bool true)
                                                                   let q860 := Cash.Proof.leaf ⟨2, 0, 0⟩ q854
                                                                   have q861 := @Cash.Proof.aj ℝ q5 q860 (Cash.Proof.leaf ⟨0, 4, 0⟩ q851)
                                                                   have q862 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q857)) (Cash.Proof.mulL _ _ _ _ _ _ q858 q859 q861)
                                                                   have q863 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ (Cash.Proof.hadd _ _ _ _ _ q760 q842 q849) q862 (@Cash.Proof.left0 ℝ _ q847 _ _ _ _
                                                                     (@Cash.Proof.right0 ℝ _ q860 _ q847 _ _ (@Cash.Proof.aj ℝ _ q847 q860) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                   let q865 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.L 97 Cash.Proof.eps)
                                                                   let q866 := Cash.Proof.pre (Cash.L.Lg q865) 1 Cash.Proof.eps
                                                                   let q867 := Cash.Proof.node (Cash.Proof.node q550 (Cash.Proof.leaf ⟨0, 1, 0⟩ q866)) q35
                                                                   have q868 := @Cash.Proof.cLeaf ℝ q5 q549 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   let q869 := Cash.Proof.leaf ⟨1, 0, 0⟩ q866
                                                                   have q870 := Cash.Proof.left0 _ _ _ _ _ q868 (@Cash.Proof.azl ℝ q5 q869)
                                                                   have q871 := Cash.Proof.both _ _ _ _ _ _ _ q870 q38 (@Cash.Proof.azr ℝ q5 q869)
                                                                   have q872 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q545) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q10)
                                                                     (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q865) q229 (@Cash.Proof.aj ℝ q5 q550 q35) q871
                                                                   have q876 := fun (q874 : Cash.L.D q765 4) => Cash.L.Product.conflict _ _ _ q234 _ _ _ q874 (@Cash.L.topD ℝ q5 q10) (Cash.L.refute _ _ q830) rfl
                                                                   have q877 := Cash.L.intersect _ _ 5 (Cash.L.refute _ _ q876) (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q232))
                                                                   have q879 := fun (q873 : Cash.L.D q865 4) => Cash.L.Product.conflict _ _ _ q232 _ _ _ q873 (@Cash.L.topD ℝ q5 q865) q877 rfl
                                                                   have q880 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q881 := @Cash.Proof.cLeaf ℝ q5 q549 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q882 := @Cash.Proof.cLeaf ℝ q5 q866 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q883 := @Cash.Proof.both ℝ _ q550 (Cash.Proof.leaf ⟨0, 1, 0⟩ q866) (Cash.Proof.leaf ⟨0, 1, 0⟩ q549) q869 Cash.Proof.z Cash.Proof.z Cash.Proof.z q881 q882
                                                                     (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q884 := Cash.Proof.both _ _ _ _ _ _ _ q883 q880 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q886 := fun (q864 : Cash.L.D q867 3) => Cash.L.orClash _ _ _ _ q872 (Cash.L.refute _ _ q879) (Cash.L.negD _ _ _ q884 q864)
                                                                   have q887 := @Cash.L.unpackD ℝ q5 q867 Cash.Proof.Kind.eq (Cash.L.refute _ _ q886)
                                                                   have q888 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048, 0⟩) (⟨0, 2048, 0⟩) (@Cash.Proof.epsR ℝ q5 q11) rfl
                                                                   have q889 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048, 0⟩) (⟨0, 2048, 0⟩) (@Cash.Proof.epsR ℝ q5 q549) rfl
                                                                   have q890 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2048, 0⟩) (⟨2048, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q866) rfl
                                                                   let q891 := Cash.Proof.leaf ⟨0, 2048, 0⟩ q549
                                                                   let q892 := Cash.Proof.leaf ⟨2048, 0, 0⟩ q866
                                                                   have q893 := Cash.Proof.mulL _ _ _ _ _ _ q889 q890 (@Cash.Proof.aj ℝ q5 q891 q892)
                                                                   let q894 := Cash.Proof.leaf ⟨0, 2048, 0⟩ q11
                                                                   have q895 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q891 q892) q894
                                                                   have q896 := Cash.Proof.heqMul _ _ _ q887 (Cash.Proof.mulL _ _ _ _ _ _ q893 q888 q895)
                                                                   let q897 := Cash.Proof.pre (Cash.L.Lg q321) 1 Cash.Proof.eps
                                                                   have q898 := @Cash.Proof.aLeaf ℝ q5 q897 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q899 := @Cash.Proof.cLeaf ℝ q5 q897 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   let q900 := Cash.Proof.pre (Cash.L.Lg q317) 1 Cash.Proof.eps
                                                                   let q901 := Cash.Proof.leaf ⟨1, 0, 0⟩ q900
                                                                   have q902 := Cash.Proof.left1 _ _ _ _ _ q899 (@Cash.Proof.azr ℝ q5 q901)
                                                                   have q903 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q321) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q317) q319 q898 q902
                                                                   have q904 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨102399488, 0, 0⟩) (⟨102399488, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q900) (@Eq.refl Bool true)
                                                                   have q905 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨102399488, 0, 0⟩) (⟨0, 204798976, 0⟩) (@Cash.Proof.epsR ℝ q5 q897) (@Eq.refl Bool true)
                                                                   let q906 := Cash.Proof.leaf ⟨102399488, 0, 0⟩ q900
                                                                   let q907 := Cash.Proof.leaf ⟨0, 204798976, 0⟩ q897
                                                                   have q908 := Cash.Proof.mulL _ _ _ _ _ _ q904 q905 (@Cash.Proof.aj ℝ q5 q906 q907)
                                                                   have q909 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q903)) q908
                                                                   let q910 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.L 12 Cash.Proof.eps)
                                                                   let q911 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.L 24 Cash.Proof.eps)
                                                                   let q912 := Cash.Proof.pre (Cash.L.Lg q910) 1 Cash.Proof.eps
                                                                   have q913 := @Cash.Proof.aLeaf ℝ q5 q912 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q914 := @Cash.Proof.cLeaf ℝ q5 q912 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   let q915 := Cash.Proof.pre (Cash.L.Lg q911) 1 Cash.Proof.eps
                                                                   let q916 := Cash.Proof.leaf ⟨1, 0, 0⟩ q915
                                                                   have q917 := Cash.Proof.left1 _ _ _ _ _ q914 (@Cash.Proof.azr ℝ q5 q916)
                                                                   have q918 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q910) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q911) q222 q913 q917
                                                                   have q919 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8192, 0, 0⟩) (⟨8192, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q915) (@Eq.refl Bool true)
                                                                   have q920 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8192, 0, 0⟩) (⟨0, 16384, 0⟩) (@Cash.Proof.epsR ℝ q5 q912) (@Eq.refl Bool true)
                                                                   let q921 := Cash.Proof.leaf ⟨8192, 0, 0⟩ q915
                                                                   let q922 := Cash.Proof.leaf ⟨0, 16384, 0⟩ q912
                                                                   have q923 := Cash.Proof.mulL _ _ _ _ _ _ q919 q920 (@Cash.Proof.aj ℝ q5 q921 q922)
                                                                   have q924 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q918)) q923
                                                                   have q925 := Cash.Proof.hadd _ _ _ _ _ q909 q924 (@Cash.Proof.right0 ℝ _ q921 q922 _ _ _ (@Cash.Proof.left0 ℝ _ q906 q907 q921 _ _ (@Cash.Proof.aj ℝ _ q906 q921)
                                                                     (@Cash.Proof.aj ℝ _ _ q907)) (@Cash.Proof.aj ℝ _ _ q922))
                                                                   let q926 := Cash.Proof.node q906 q921
                                                                   let q927 := Cash.Proof.node q892 q926
                                                                   have q928 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q892 q926) (@Cash.Proof.aj ℝ q5 q927 q907)
                                                                   let q929 := Cash.Proof.node q927 q907
                                                                   have q930 := Cash.Proof.left1 _ _ _ _ _ q928 (@Cash.Proof.aj ℝ q5 q891 q929)
                                                                   have q931 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q891 q929) (Cash.Proof.node q922 q894)
                                                                   have q932 := Cash.Proof.both _ _ _ _ _ _ _ q930 (@Cash.Proof.ajs ℝ q5 q894 q922) q931
                                                                   have q933 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q896 q925 q932
                                                                   let q935 := Cash.Proof.pre (Real.log q2) 1 Cash.Proof.eps
                                                                   let q936 := Cash.Proof.leaf ⟨1, 0, 0⟩ q935
                                                                   let q937 := Cash.Proof.node (Cash.Proof.node q936 q42) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                   have q938 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q6) rfl
                                                                   have q939 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 (Nat.cast p.half)) q938
                                                                   have q940 := Eq.trans (@Cash.Rules.castNatMul ℝ q5 2 p.half) q939
                                                                   have q941 := Cash.L.linkGiven _ _ _ q940 (@Cash.Proof.normAtom ℝ q5 (Real.log q2))
                                                                   have q942 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q45 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7) q941 q938 (@Cash.Proof.ajs ℝ _ _ q9)
                                                                     (@Cash.Proof.both ℝ _ _ _ q9 _ q936 _ q936 (@Cash.Proof.left1 ℝ _ q936 q42 q9 _ q936 q34 (@Cash.Proof.azr ℝ _ q936)) q46 (@Cash.Proof.azr ℝ _ q936))
                                                                   have q943 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                                                                   have q944 := @Cash.L.weaken ℝ _ q7 1 3 rfl (Cash.L.refute _ _ q28)
                                                                   have q945 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q943 q944
                                                                   have q946 := fun (q934 : Cash.L.D q937 3) => Cash.L.orClash _ _ _ _ q942 q945 q934
                                                                   have q947 := @Cash.L.unpackD ℝ q5 q937 Cash.Proof.Kind.eq (Cash.L.refute _ _ q946)
                                                                   have q948 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q50 rfl
                                                                   have q949 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q935) (@Eq.refl Bool true)
                                                                   have q950 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
                                                                   let q951 := Cash.Proof.leaf ⟨0, 1, 0⟩ q935
                                                                   have q952 := Cash.Proof.mulL _ _ _ _ _ _ q949 q950 (@Cash.Proof.aj ℝ q5 q951 q9)
                                                                   have q953 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q951 q9) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                   have q954 := Cash.Proof.heqMul _ _ _ q947 (Cash.Proof.mulL _ _ _ _ _ _ q952 q948 q953)
                                                                   let q956 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.L 3 Cash.Proof.eps)
                                                                   let q957 := Cash.Proof.pre (Cash.L.Lg q956) 1 Cash.Proof.eps
                                                                   let q958 := Cash.Proof.node (Cash.Proof.node q655 (Cash.Proof.leaf ⟨0, 1, 0⟩ q957)) q35
                                                                   have q959 := @Cash.Proof.cLeaf ℝ q5 q654 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   let q960 := Cash.Proof.leaf ⟨1, 0, 0⟩ q957
                                                                   have q961 := Cash.Proof.left0 _ _ _ _ _ q959 (@Cash.Proof.azl ℝ q5 q960)
                                                                   have q962 := Cash.Proof.both _ _ _ _ _ _ _ q961 q38 (@Cash.Proof.azr ℝ q5 q960)
                                                                   have q963 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q651 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q10) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q956) q214
                                                                     (@Cash.Proof.aj ℝ q5 q655 q35) q962
                                                                   let q966 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.L 6 Cash.Proof.eps)
                                                                   have q972 := fun (q970 : Cash.L.D q545 4) => Cash.L.Product.conflict _ _ _ q229 _ _ _ q970 (@Cash.L.topD ℝ q5 q10) (Cash.L.refute _ _ q879) rfl
                                                                   have q973 := Cash.L.intersect _ _ 5 (Cash.L.refute _ _ q972) (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q227))
                                                                   have q975 := fun (q969 : Cash.L.D q544 6) => Cash.L.Product.conflict _ _ _ q227 _ 5 _ q969 (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q224)) q973 rfl
                                                                   have q977 := fun (q968 : Cash.L.D q911 6) => Cash.L.Product.conflict _ _ _ q224 _ 5 _ q968 (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q222)) (Cash.L.refute _ _ q975) rfl
                                                                   have q979 := fun (q967 : Cash.L.D q910 6) => Cash.L.Product.conflict _ _ _ q222 _ 5 _ q967 (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q219)) (Cash.L.refute _ _ q977) rfl
                                                                   have q981 := fun (q965 : Cash.L.D q966 6) => Cash.L.Product.conflict _ _ _ q219 _ 5 _ q965 (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q217)) (Cash.L.refute _ _ q979) rfl
                                                                   have q983 := fun (q964 : Cash.L.D q956 4) => Cash.L.Product.conflict _ _ _ q217 _ _ _ q964 (@Cash.L.topD ℝ q5 q956) (Cash.L.refute _ _ q981) rfl
                                                                   have q984 := @Cash.Proof.cLeaf ℝ q5 q654 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q985 := @Cash.Proof.cLeaf ℝ q5 q957 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q986 := @Cash.Proof.both ℝ _ q655 (Cash.Proof.leaf ⟨0, 1, 0⟩ q957) (Cash.Proof.leaf ⟨0, 1, 0⟩ q654) q960 Cash.Proof.z Cash.Proof.z Cash.Proof.z q984 q985
                                                                     (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q987 := Cash.Proof.both _ _ _ _ _ _ _ q986 q880 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q989 := fun (q955 : Cash.L.D q958 3) => Cash.L.orClash _ _ _ _ q963 (Cash.L.refute _ _ q983) (Cash.L.negD _ _ _ q987 q955)
                                                                   have q990 := @Cash.L.unpackD ℝ q5 q958 Cash.Proof.Kind.eq (Cash.L.refute _ _ q989)
                                                                   have q991 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 65536, 0⟩) (⟨0, 65536, 0⟩) (@Cash.Proof.epsR ℝ q5 q11) rfl
                                                                   have q992 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 65536, 0⟩) (⟨0, 65536, 0⟩) (@Cash.Proof.epsR ℝ q5 q654) rfl
                                                                   have q993 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 65536, 0⟩) (⟨65536, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q957) rfl
                                                                   let q994 := Cash.Proof.leaf ⟨0, 65536, 0⟩ q654
                                                                   let q995 := Cash.Proof.leaf ⟨65536, 0, 0⟩ q957
                                                                   have q996 := Cash.Proof.mulL _ _ _ _ _ _ q992 q993 (@Cash.Proof.aj ℝ q5 q994 q995)
                                                                   let q997 := Cash.Proof.leaf ⟨0, 65536, 0⟩ q11
                                                                   have q998 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q994 q995) q997
                                                                   have q999 := Cash.Proof.heqMul _ _ _ q990 (Cash.Proof.mulL _ _ _ _ _ _ q996 q991 q998)
                                                                   let q1000 := Cash.Proof.node q951 q995
                                                                   have q1001 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q951 q995) (@Cash.Proof.aj ℝ q5 q1000 q9)
                                                                   let q1002 := Cash.Proof.node q1000 q9
                                                                   have q1003 := Cash.Proof.right1 _ _ _ _ _ q1001 (@Cash.Proof.aj ℝ q5 q994 q1002)
                                                                   have q1004 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q997
                                                                   let q1005 := Cash.Proof.node q997 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                   have q1006 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q994 q1002) q1005
                                                                   have q1007 := Cash.Proof.hadd _ _ _ _ _ q954 q999 (Cash.Proof.both _ _ _ _ _ _ _ q1003 q1004 q1006)
                                                                   have q1008 := @Cash.Proof.aLeaf ℝ q5 q627 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1009 := @Cash.Proof.cLeaf ℝ q5 q627 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1010 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q851)
                                                                   have q1011 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q623) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q789) q258 q1008
                                                                     (Cash.Proof.left0 _ _ _ _ _ q1009 q1010)
                                                                   have q1012 := @Cash.Proof.cLeaf ℝ q5 q851 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q1013 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q627) (Cash.Proof.leaf ⟨1, 0, 0⟩ q851) (Cash.Proof.leaf ⟨2, 0, 0⟩ q627) (Cash.Proof.leaf
                                                                     ⟨0, 1, 0⟩ q851) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1009 q1012 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1014 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q627) rfl
                                                                   have q1015 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q851) rfl
                                                                   let q1016 := Cash.Proof.leaf ⟨0, 1, 1⟩ q851
                                                                   have q1017 := Cash.Proof.mulL _ _ _ _ _ _ q1014 q1015 (@Cash.Proof.aj ℝ q5 q628 q1016)
                                                                   have q1018 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q1017 (Cash.L.negD _ _ 4 q1013 (Cash.L.packD _ _ q1011))
                                                                   have q1019 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q628 q1016) Cash.Proof.Kind.eq q1018
                                                                   have q1020 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q5 q627) rfl
                                                                   have q1021 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q851) rfl
                                                                   let q1022 := Cash.Proof.leaf ⟨0, 8, 0⟩ q627
                                                                   let q1023 := Cash.Proof.leaf ⟨4, 0, 0⟩ q851
                                                                   have q1024 := Cash.Proof.mulL _ _ _ _ _ _ q1020 q1021 (@Cash.Proof.aj ℝ q5 q1022 q1023)
                                                                   let q1025 := Cash.Proof.node q1000 q1023
                                                                   have q1026 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q1000 q1023) (@Cash.Proof.aj ℝ q5 q1025 q9)
                                                                   let q1027 := Cash.Proof.node q1022 q994
                                                                   let q1028 := Cash.Proof.node q1025 q9
                                                                   have q1029 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q994 q1022) q1026 (@Cash.Proof.aj ℝ q5 q1027 q1028)
                                                                   have q1030 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q1027 q1028) q1005
                                                                   have q1031 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1007 (Cash.Proof.heqMul _ _ _ q1019 q1024) (Cash.Proof.left0 _ _ _ _ _ q1029 q1030)
                                                                   let q1032 := Cash.Proof.node q927 q1025
                                                                   let q1033 := Cash.Proof.node q907 q9
                                                                   have q1034 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q927 q1025) (@Cash.Proof.aj ℝ q5 q907 q9) (@Cash.Proof.aj ℝ q5 q1032 q1033)
                                                                   let q1035 := Cash.Proof.node q891 q1027
                                                                   let q1036 := Cash.Proof.node q1032 q1033
                                                                   have q1037 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q891 q1027) q1034 (@Cash.Proof.aj ℝ q5 q1035 q1036)
                                                                   have q1038 := @Cash.Proof.aLeaf ℝ q5 q11 (⟨0, 2048, 0⟩) (⟨0, 65536, 0⟩) (⟨0, 67584, 0⟩) rfl
                                                                   let q1039 := Cash.Proof.leaf ⟨0, 67584, 0⟩ q11
                                                                   have q1040 := @Cash.Proof.aj ℝ q5 q1039 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                   let q1041 := Cash.Proof.node q1039 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                   have q1042 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q1038 q1040) (@Cash.Proof.aj ℝ q5 q922 q1041)
                                                                   have q1043 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q1035 q1036) (Cash.Proof.node q922 q1041)
                                                                   have q1044 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q933 q1031 (Cash.Proof.both _ _ _ _ _ _ _ q1037 q1042 q1043)
                                                                   have q1045 := @Cash.Proof.cLeaf ℝ q5 q851 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                                   have q1046 := @Cash.Proof.right1 ℝ _ q1000 q1023 (Cash.Proof.leaf ⟨0, 4, 0⟩ q851) Cash.Proof.z q1000 q1045 (@Cash.Proof.azr ℝ q5 q1000)
                                                                   have q1047 := Cash.Proof.right1 _ _ _ _ _ q1046 (@Cash.Proof.aj ℝ q5 q927 q1000)
                                                                   let q1048 := Cash.Proof.node q847 q860
                                                                   let q1049 := Cash.Proof.node q927 q1000
                                                                   have q1050 := Cash.Proof.left1 _ _ _ _ _ q1047 (@Cash.Proof.aj ℝ q5 q1048 q1049)
                                                                   let q1051 := Cash.Proof.node q1048 q1049
                                                                   have q1052 := Cash.Proof.right0 _ _ _ _ _ q1050 (@Cash.Proof.aj ℝ q5 q1051 q1033)
                                                                   have q1053 := @Cash.Proof.aj ℝ q5 q1035 (Cash.Proof.node q1051 q1033)
                                                                   have q1054 := @Cash.Proof.aLeaf ℝ q5 q11 (⟨0, 1024, 0⟩) (⟨0, 67584, 0⟩) (⟨0, 68608, 0⟩) rfl
                                                                   have q1055 := @Cash.Proof.aj ℝ q5 q840 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                   let q1056 := Cash.Proof.node q840 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                   have q1057 := Cash.Proof.left0 _ _ _ _ _ q1055 (@Cash.Proof.aj ℝ q5 q1056 q758)
                                                                   let q1058 := Cash.Proof.leaf ⟨0, 68608, 0⟩ q11
                                                                   let q1059 := Cash.Proof.node q1056 q758
                                                                   have q1060 := Cash.Proof.both _ _ _ _ _ _ _ q1054 q1057 (@Cash.Proof.aj ℝ q5 q1058 q1059)
                                                                   let q1061 := Cash.Proof.node q757 q922
                                                                   let q1062 := Cash.Proof.node q1058 q1059
                                                                   have q1063 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q757 q922) q1060 (@Cash.Proof.aj ℝ q5 q1061 q1062)
                                                                   have q1064 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q1052 q1053) q1063 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q1065 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q863 q1044 q1064
                                                                   have q1066 := @Cash.Proof.aLeaf ℝ q5 q668 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1067 := @Cash.Proof.cLeaf ℝ q5 q668 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   let q1068 := Cash.Proof.pre (Cash.L.Lg q325) 1 Cash.Proof.eps
                                                                   let q1069 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1068
                                                                   have q1070 := Cash.Proof.left0 _ _ _ _ _ q1067 (@Cash.Proof.azl ℝ q5 q1069)
                                                                   have q1071 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q329) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q325) q327 q1066 q1070
                                                                   have q1072 := @Cash.Proof.cLeaf ℝ q5 q1068 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q1073 := Cash.Proof.both _ _ _ _ _ _ _ q1067 q1072 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1074 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q668) rfl
                                                                   have q1075 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q1068) rfl
                                                                   let q1076 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1068
                                                                   have q1077 := Cash.Proof.mulL _ _ _ _ _ _ q1074 q1075 (@Cash.Proof.aj ℝ q5 q669 q1076)
                                                                   have q1078 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q1077 (Cash.L.negD _ _ 4 q1073 (Cash.L.packD _ _ q1071))
                                                                   have q1079 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q669 q1076) Cash.Proof.Kind.eq q1078
                                                                   have q1080 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 409597952, 0⟩) (⟨0, 409597952, 0⟩) (@Cash.Proof.epsR ℝ q5 q668) rfl
                                                                   have q1081 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 409597952, 0⟩) (⟨204798976, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q1068) rfl
                                                                   let q1082 := Cash.Proof.leaf ⟨0, 409597952, 0⟩ q668
                                                                   let q1083 := Cash.Proof.leaf ⟨204798976, 0, 0⟩ q1068
                                                                   have q1084 := Cash.Proof.mulL _ _ _ _ _ _ q1080 q1081 (@Cash.Proof.aj ℝ q5 q1082 q1083)
                                                                   let q1085 := Cash.Proof.pre (Cash.L.Lg q357) 1 Cash.Proof.eps
                                                                   have q1086 := @Cash.Proof.aLeaf ℝ q5 q1085 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1087 := @Cash.Proof.cLeaf ℝ q5 q1085 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1088 := @Cash.Proof.left1 ℝ _ q516 (Cash.Proof.leaf ⟨0, 2, 0⟩ q1085) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1085) Cash.Proof.z q516 q1087 (@Cash.Proof.azr ℝ q5 q516)
                                                                   have q1089 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q357) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q355) q75 q1086 q1088
                                                                   have q1090 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨127999360000, 0, 0⟩) (⟨127999360000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q514) rfl
                                                                   have q1091 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨127999360000, 0, 0⟩) (⟨0, 255998720000, 0⟩) (@Cash.Proof.epsR ℝ q5 q1085) (@Eq.refl Bool true)
                                                                   let q1092 := Cash.Proof.leaf ⟨127999360000, 0, 0⟩ q514
                                                                   let q1093 := Cash.Proof.leaf ⟨0, 255998720000, 0⟩ q1085
                                                                   have q1094 := Cash.Proof.mulL _ _ _ _ _ _ q1090 q1091 (@Cash.Proof.aj ℝ q5 q1092 q1093)
                                                                   have q1095 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1089)) q1094
                                                                   have q1096 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q1079 q1084) q1095 (@Cash.Proof.right0 ℝ _ q1092 q1093 _ _ _ (@Cash.Proof.left1 ℝ _ q1082 q1083 q1092 _ _
                                                                     (@Cash.Proof.aj ℝ _ q1083 q1092) (@Cash.Proof.aj ℝ _ q1082 _)) (@Cash.Proof.aj ℝ _ _ q1093))
                                                                   let q1097 := Cash.Proof.node q994 q1082
                                                                   have q1098 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q994 q1082) (@Cash.Proof.aj ℝ q5 q1022 q1097)
                                                                   let q1099 := Cash.Proof.node q1022 q1097
                                                                   have q1100 := Cash.Proof.left1 _ _ _ _ _ q1098 (@Cash.Proof.aj ℝ q5 q891 q1099)
                                                                   let q1101 := Cash.Proof.node q1083 q1092
                                                                   let q1102 := Cash.Proof.node q1051 q1101
                                                                   have q1103 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q1051 q1101) (@Cash.Proof.aj ℝ q5 q1102 q1033)
                                                                   let q1104 := Cash.Proof.node q891 q1099
                                                                   let q1105 := Cash.Proof.node q1102 q1033
                                                                   have q1106 := Cash.Proof.both _ _ _ _ _ _ _ q1100 q1103 (@Cash.Proof.aj ℝ q5 q1104 q1105)
                                                                   let q1107 := Cash.Proof.node q1061 q1093
                                                                   have q1108 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q1061 q1093) (@Cash.Proof.aj ℝ q5 q1107 q1062)
                                                                   have q1109 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q1104 q1105) (Cash.Proof.node q1107 q1062)
                                                                   have q1110 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q1065 q1096 (Cash.Proof.both _ _ _ _ _ _ _ q1106 q1108 q1109)
                                                                   let q1111 := Cash.Proof.pre (Cash.L.Lg q775) 1 Cash.Proof.eps
                                                                   have q1112 := @Cash.Proof.aLeaf ℝ q5 q1111 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1113 := @Cash.Proof.cLeaf ℝ q5 q1111 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   let q1114 := Cash.Proof.pre (Cash.L.Lg q777) 1 Cash.Proof.eps
                                                                   let q1115 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1114
                                                                   have q1116 := Cash.Proof.left1 _ _ _ _ _ q1113 (@Cash.Proof.azr ℝ q5 q1115)
                                                                   have q1117 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q775) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q777) q239 q1112 q1116
                                                                   have q1118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q1114) (@Eq.refl Bool true)
                                                                   have q1119 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨256, 0, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q5 q1111) (@Eq.refl Bool true)
                                                                   let q1120 := Cash.Proof.leaf ⟨256, 0, 0⟩ q1114
                                                                   let q1121 := Cash.Proof.leaf ⟨0, 512, 0⟩ q1111
                                                                   have q1122 := Cash.Proof.mulL _ _ _ _ _ _ q1118 q1119 (@Cash.Proof.aj ℝ q5 q1120 q1121)
                                                                   have q1123 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1117)) q1122
                                                                   have q1124 := @Cash.Proof.aLeaf ℝ q5 q915 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1125 := @Cash.Proof.cLeaf ℝ q5 q915 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1126 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q546)
                                                                   have q1127 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q911) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q544) q224 q1124
                                                                     (Cash.Proof.left0 _ _ _ _ _ q1125 q1126)
                                                                   have q1128 := @Cash.Proof.cLeaf ℝ q5 q546 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q1129 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q915) (Cash.Proof.leaf ⟨1, 0, 0⟩ q546) (Cash.Proof.leaf ⟨2, 0, 0⟩ q915) (Cash.Proof.leaf
                                                                     ⟨0, 1, 0⟩ q546) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1125 q1128 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1130 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q915) rfl
                                                                   have q1131 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q546) rfl
                                                                   let q1132 := Cash.Proof.leaf ⟨0, 1, 1⟩ q546
                                                                   have q1133 := Cash.Proof.mulL _ _ _ _ _ _ q1130 q1131 (@Cash.Proof.aj ℝ q5 q916 q1132)
                                                                   have q1134 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q1133 (Cash.L.negD _ _ 4 q1129 (Cash.L.packD _ _ q1127))
                                                                   have q1135 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q916 q1132) Cash.Proof.Kind.eq q1134
                                                                   have q1136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8192, 0⟩) (⟨0, 8192, 0⟩) (@Cash.Proof.epsR ℝ q5 q915) rfl
                                                                   have q1137 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8192, 0⟩) (⟨4096, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q546) rfl
                                                                   let q1138 := Cash.Proof.leaf ⟨0, 8192, 0⟩ q915
                                                                   let q1139 := Cash.Proof.leaf ⟨4096, 0, 0⟩ q546
                                                                   have q1140 := Cash.Proof.mulL _ _ _ _ _ _ q1136 q1137 (@Cash.Proof.aj ℝ q5 q1138 q1139)
                                                                   have q1141 := Cash.Proof.preB ((Stage.e p).s) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q1142 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1141 rfl
                                                                   have q1143 := @Cash.Proof.aLeaf ℝ q5 q205 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   let q1144 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.e p).s 2 Cash.Proof.eps)
                                                                   have q1145 := @Cash.Proof.cLeaf ℝ q5 q205 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   let q1146 := Cash.Proof.pre (Cash.L.Lg q1144) 1 Cash.Proof.eps
                                                                   let q1147 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1146
                                                                   have q1148 := Cash.Proof.left0 _ _ _ _ _ q1145 (@Cash.Proof.azl ℝ q5 q1147)
                                                                   have q1149 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q204) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q1144) q1142 q1143 q1148
                                                                   have q1150 := @Cash.Proof.cLeaf ℝ q5 q1146 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q1151 := Cash.Proof.both _ _ _ _ _ _ _ q1145 q1150 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1152 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q205) rfl
                                                                   have q1153 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q1146) rfl
                                                                   have q1154 := Cash.Proof.mulL _ _ _ _ _ _ q1152 q1153 (@Cash.Proof.aj ℝ _ q206 _)
                                                                   have q1155 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q1154 (Cash.L.negD _ _ 4 q1151 (Cash.L.packD _ _ q1149))
                                                                   have q1156 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q206 (Cash.Proof.leaf ⟨0, 1, 1⟩ q1146)) Cash.Proof.Kind.eq q1155
                                                                   have q1157 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q205) rfl
                                                                   have q1158 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q1146) rfl
                                                                   have q1159 := Cash.Proof.mulL _ _ _ _ _ _ q1157 q1158 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q1160 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q1135 q1140) (Cash.Proof.heqMul _ _ _ q1156 q1159) (@Cash.Proof.right1 ℝ _ _ _ _ _ _
                                                                     (@Cash.Proof.left1 ℝ _ q1138 q1139 _ _ _ (@Cash.Proof.aj ℝ _ q1139 _) (@Cash.Proof.aj ℝ _ q1138 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                   let q1162 := Cash.Proof.node q64 (Cash.Proof.node q1069 (Cash.Proof.leaf ⟨0, 1, 0⟩ q897))
                                                                   have q1163 := @Cash.Proof.cLeaf ℝ q5 q1068 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q1164 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q897)
                                                                   have q1165 := Cash.Proof.both _ _ _ _ _ _ _ q108 (Cash.Proof.left0 _ _ _ _ _ q1163 q1164) q1164
                                                                   have q1166 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q325) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q62)
                                                                     (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q321) q323 (@Cash.Proof.ajs ℝ q5 q1069 q64) q1165
                                                                   have q1167 := @Cash.L.weaken ℝ _ q321 1 3 rfl (Cash.L.refute _ _ q462)
                                                                   have q1168 := @Cash.Proof.cLeaf ℝ q5 q897 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q1169 := @Cash.Proof.both ℝ _ q1069 (Cash.Proof.leaf ⟨0, 1, 0⟩ q897) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1068) (Cash.Proof.leaf
                                                                     ⟨1, 0, 0⟩ q897) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1072 q1168 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1170 := Cash.Proof.both _ _ _ _ _ _ _ q110 q1169 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1172 := fun (q1161 : Cash.L.D q1162 3) => Cash.L.orClash _ _ _ _ q1166 q1167 (Cash.L.negD _ _ _ q1170 q1161)
                                                                   have q1173 := @Cash.L.unpackD ℝ q5 q1162 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1172)
                                                                   have q1174 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 204798976, 0⟩) (⟨0, 204798976, 0⟩) (@Cash.Proof.epsR ℝ q5 q63) rfl
                                                                   have q1175 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 204798976, 0⟩) (⟨0, 204798976, 0⟩) (@Cash.Proof.epsR ℝ q5 q1068) rfl
                                                                   have q1176 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 204798976, 0⟩) (⟨204798976, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q897) rfl
                                                                   let q1177 := Cash.Proof.leaf ⟨0, 204798976, 0⟩ q1068
                                                                   let q1178 := Cash.Proof.leaf ⟨204798976, 0, 0⟩ q897
                                                                   have q1179 := Cash.Proof.mulL _ _ _ _ _ _ q1175 q1176 (@Cash.Proof.aj ℝ q5 q1177 q1178)
                                                                   let q1180 := Cash.Proof.leaf ⟨0, 204798976, 0⟩ q63
                                                                   have q1181 := @Cash.Proof.aj ℝ q5 q1180 (Cash.Proof.node q1177 q1178)
                                                                   have q1182 := Cash.Proof.heqMul _ _ _ q1173 (Cash.Proof.mulL _ _ _ _ _ _ q1174 q1179 q1181)
                                                                   have q1183 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1160 q1182 (@Cash.Proof.both ℝ _ _ _ q1180 _ _ _ _ (@Cash.Proof.ajs ℝ _ _ q1180)
                                                                     (@Cash.Proof.both ℝ _ q1138 _ q1177 q1178 _ _ _ (@Cash.Proof.aj ℝ _ q1138 q1177) (@Cash.Proof.aj ℝ _ _ q1178) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                   let q1184 := Cash.Proof.node (Cash.Proof.node q1139 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1146)) q1178
                                                                   let q1185 := Cash.Proof.node q1138 q1177
                                                                   let q1186 := Cash.Proof.node q1120 q1184
                                                                   have q1187 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q1120 q1184) (@Cash.Proof.aj ℝ q5 q1185 q1186)
                                                                   let q1188 := Cash.Proof.leaf ⟨2, 0, 0⟩ q205
                                                                   let q1189 := Cash.Proof.node q1180 q1188
                                                                   let q1190 := Cash.Proof.node q1185 q1186
                                                                   have q1191 := Cash.Proof.right1 _ _ _ _ _ q1187 (@Cash.Proof.aj ℝ q5 q1189 q1190)
                                                                   have q1192 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q1189 q1190) q1121
                                                                   have q1193 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q1123 q1183 (Cash.Proof.left0 _ _ _ _ _ q1191 q1192)
                                                                   let q1195 := Cash.Proof.node q64 (Cash.Proof.node q901 (Cash.Proof.leaf ⟨0, 1, 0⟩ q570))
                                                                   have q1196 := @Cash.Proof.cLeaf ℝ q5 q900 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q1197 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q570)
                                                                   have q1198 := Cash.Proof.both _ _ _ _ _ _ _ q108 (Cash.Proof.left0 _ _ _ _ _ q1196 q1197) q1197
                                                                   have q1199 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q317) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q62)
                                                                     (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q313) q315 (@Cash.Proof.ajs ℝ q5 q901 q64) q1198
                                                                   have q1200 := @Cash.L.weaken ℝ _ q313 1 3 rfl (Cash.L.refute _ _ q466)
                                                                   have q1201 := @Cash.Proof.cLeaf ℝ q5 q900 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q1202 := @Cash.Proof.cLeaf ℝ q5 q570 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q1203 := @Cash.Proof.both ℝ _ q901 (Cash.Proof.leaf ⟨0, 1, 0⟩ q570) (Cash.Proof.leaf ⟨0, 1, 0⟩ q900) (Cash.Proof.leaf
                                                                     ⟨1, 0, 0⟩ q570) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1201 q1202 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1204 := Cash.Proof.both _ _ _ _ _ _ _ q110 q1203 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1206 := fun (q1194 : Cash.L.D q1195 3) => Cash.L.orClash _ _ _ _ q1199 q1200 (Cash.L.negD _ _ _ q1204 q1194)
                                                                   have q1207 := @Cash.L.unpackD ℝ q5 q1195 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1206)
                                                                   have q1208 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 102399488, 0⟩) (⟨0, 102399488, 0⟩) (@Cash.Proof.epsR ℝ q5 q63) rfl
                                                                   have q1209 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 102399488, 0⟩) (⟨0, 102399488, 0⟩) (@Cash.Proof.epsR ℝ q5 q900) rfl
                                                                   have q1210 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 102399488, 0⟩) (⟨102399488, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q570) rfl
                                                                   let q1211 := Cash.Proof.leaf ⟨0, 102399488, 0⟩ q900
                                                                   let q1212 := Cash.Proof.leaf ⟨102399488, 0, 0⟩ q570
                                                                   have q1213 := Cash.Proof.mulL _ _ _ _ _ _ q1209 q1210 (@Cash.Proof.aj ℝ q5 q1211 q1212)
                                                                   let q1214 := Cash.Proof.leaf ⟨0, 102399488, 0⟩ q63
                                                                   have q1215 := @Cash.Proof.aj ℝ q5 q1214 (Cash.Proof.node q1211 q1212)
                                                                   have q1216 := Cash.Proof.heqMul _ _ _ q1207 (Cash.Proof.mulL _ _ _ _ _ _ q1208 q1213 q1215)
                                                                   let q1218 := Cash.Proof.pre (Real.log q3) 1 Cash.Proof.eps
                                                                   let q1219 := Cash.Proof.leaf ⟨0, 1, 0⟩ q1218
                                                                   let q1220 := Cash.Proof.node q1147 q1219
                                                                   let q1222 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                                   have q1223 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q2))
                                                                   have q1229 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                   have q1230 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ q6)
                                                                   have q1231 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (Cash.Proof.normNeg _ _ _ q940 q1229) q1230
                                                                   have q1233 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q6) rfl
                                                                   have q1234 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q1233 (@Cash.L.negD ℝ _ q7 _ 1 q22 (Cash.L.refute _ _ q28))
                                                                   have q1236 := fun (q1228 : q2 ≤ 0) => have q1232 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q1231 q1228 :); have q1235 := (Cash.L.intersect _ 5 _
                                                                     (Cash.L.packD _ _ q1232) q1234 :); (Cash.L.botD _ q1235 :)
                                                                   have q1237 := fun (q1221 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q1222) 6) => have q1227 := (fun (q1224 : 0 < q2⁻¹) =>
                                                                     have q1225 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ q2 q2 _ _ q940 q940
                                                                     (@Cash.Proof.normAtom ℝ _ q3)) q800 (@Cash.Proof.azr ℝ _ _)) q1224 :); have q1226 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q1225) q1221 :); (Cash.L.botD _ q1226 :) :);
                                                                     (Or.elim (And.left q1223) q1227 q1236 :)
                                                                   have q1238 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q5 ((Stage.e p).s))
                                                                   have q1239 := @Cash.Proof.cLeaf ℝ q5 q1222 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q1240 := @Cash.Proof.normNeg ℝ _ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1222) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1222) (@Cash.Proof.normAtom ℝ q5 q3) q1239
                                                                   have q1241 := @Cash.Proof.aj ℝ q5 q1144 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1222)
                                                                   have q1242 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1238 q1142) q1240 q1241
                                                                   have q1244 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ _ _)
                                                                   have q1245 := @Cash.Proof.cLeaf ℝ q5 q1222 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q1246 := @Cash.Proof.left1 ℝ _ q1144 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1222) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1222) Cash.Proof.z q1144 q1245 (@Cash.Proof.azr ℝ q5 q1144)
                                                                   have q1247 := @Cash.Proof.cLeaf ℝ q5 q1218 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   let q1248 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1218
                                                                   have q1249 := @Cash.Proof.left1 ℝ _ q1147 q1219 q1248 Cash.Proof.z q1147 q1247 (@Cash.Proof.azr ℝ q5 q1147)
                                                                   let q1253 := Cash.Proof.node q1147 q1212
                                                                   have q1254 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q1212 q1147) (@Cash.Proof.aj ℝ q5 q1211 q1253)
                                                                   let q1255 := Cash.Proof.node q1211 q1253
                                                                   have q1256 := Cash.Proof.left1 _ _ _ _ _ q1254 (@Cash.Proof.aj ℝ q5 q1214 q1255)
                                                                   have q1257 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q1214 q1255) q1219
                                                                   have q1259 := Cash.Proof.preB q60 _ _ _ 625 625 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q1260 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1259 rfl
                                                                   let q1261 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 625 Cash.Proof.eps)
                                                                   let q1262 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 1250 Cash.Proof.eps)
                                                                   let q1263 := Cash.Proof.pre (Cash.L.Lg q1261) 1 Cash.Proof.eps
                                                                   have q1264 := @Cash.Proof.aLeaf ℝ q5 q1263 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1265 := @Cash.Proof.cLeaf ℝ q5 q1263 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   let q1266 := Cash.Proof.pre (Cash.L.Lg q1262) 1 Cash.Proof.eps
                                                                   let q1267 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1266
                                                                   have q1268 := Cash.Proof.left1 _ _ _ _ _ q1265 (@Cash.Proof.azr ℝ q5 q1267)
                                                                   have q1269 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q1261) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q1262) q1260 q1264 q1268
                                                                   have q1270 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1599992, 0, 0⟩) (⟨1599992, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q1266) (@Eq.refl Bool true)
                                                                   have q1271 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1599992, 0, 0⟩) (⟨0, 3199984, 0⟩) (@Cash.Proof.epsR ℝ q5 q1263) (@Eq.refl Bool true)
                                                                   let q1272 := Cash.Proof.leaf ⟨1599992, 0, 0⟩ q1266
                                                                   let q1273 := Cash.Proof.leaf ⟨0, 3199984, 0⟩ q1263
                                                                   have q1274 := Cash.Proof.mulL _ _ _ _ _ _ q1270 q1271 (@Cash.Proof.aj ℝ q5 q1272 q1273)
                                                                   have q1275 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1269)) q1274
                                                                   let q1276 := Cash.Proof.node q1212 q1272
                                                                   have q1277 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q1212 q1272) (@Cash.Proof.aj ℝ q5 q1147 q1276)
                                                                   let q1278 := Cash.Proof.node q1147 q1276
                                                                   have q1279 := Cash.Proof.left1 _ _ _ _ _ q1277 (@Cash.Proof.aj ℝ q5 q1211 q1278)
                                                                   let q1280 := Cash.Proof.node q1211 q1278
                                                                   have q1281 := Cash.Proof.left1 _ _ _ _ _ q1279 (@Cash.Proof.aj ℝ q5 q1214 q1280)
                                                                   have q1282 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q1214 q1280) (Cash.Proof.node q1273 q1219)
                                                                   have q1283 := Cash.Proof.both _ _ _ _ _ _ _ q1281 (@Cash.Proof.ajs ℝ q5 q1219 q1273) q1282
                                                                   have q1285 := @Cash.Proof.cLeaf ℝ q5 q1146 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q1286 := @Cash.Proof.left1 ℝ _ q1139 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1146) q1147 Cash.Proof.z q1139 q1285 (@Cash.Proof.azr ℝ q5 q1139)
                                                                   have q1287 := Cash.Proof.left0 _ _ _ _ _ q1286 (@Cash.Proof.aj ℝ q5 q1139 q1178)
                                                                   let q1288 := Cash.Proof.node q1139 q1178
                                                                   have q1289 := Cash.Proof.left1 _ _ _ _ _ q1287 (@Cash.Proof.aj ℝ q5 q1120 q1288)
                                                                   let q1290 := Cash.Proof.node q1120 q1288
                                                                   have q1291 := Cash.Proof.right0 _ _ _ _ _ q1289 (@Cash.Proof.aj ℝ q5 q1290 q1276)
                                                                   let q1292 := Cash.Proof.node q1211 q1138
                                                                   have q1293 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q1138 q1211) (@Cash.Proof.aj ℝ q5 q1292 q1177)
                                                                   let q1294 := Cash.Proof.node q1292 q1177
                                                                   let q1295 := Cash.Proof.node q1290 q1276
                                                                   have q1296 := Cash.Proof.both _ _ _ _ _ _ _ q1293 q1291 (@Cash.Proof.aj ℝ q5 q1294 q1295)
                                                                   have q1297 := @Cash.Proof.aLeaf ℝ q5 q63 (⟨0, 204798976, 0⟩) (⟨0, 102399488, 0⟩) (⟨0, 307198464, 0⟩) rfl
                                                                   let q1298 := Cash.Proof.leaf ⟨0, 307198464, 0⟩ q63
                                                                   have q1299 := Cash.Proof.left0 _ _ _ _ _ q1297 (@Cash.Proof.aj ℝ q5 q1298 q1188)
                                                                   let q1300 := Cash.Proof.node q1298 q1188
                                                                   let q1301 := Cash.Proof.node q1294 q1295
                                                                   have q1302 := Cash.Proof.both _ _ _ _ _ _ _ q1299 q1296 (@Cash.Proof.aj ℝ q5 q1300 q1301)
                                                                   let q1303 := Cash.Proof.node q1273 q1121
                                                                   have q1304 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q1121 q1273) (@Cash.Proof.aj ℝ q5 q1303 q1219)
                                                                   have q1305 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q1300 q1301) (Cash.Proof.node q1303 q1219)
                                                                   have q1307 := @Cash.Proof.cLeaf ℝ q5 q900 (⟨102399488, 0, 0⟩) (⟨0, 102399488, 0⟩) rfl
                                                                   have q1308 := @Cash.Proof.cLeaf ℝ q5 q915 (⟨8192, 0, 0⟩) (⟨0, 8192, 0⟩) rfl
                                                                   have q1309 := @Cash.Proof.both ℝ _ q906 q921 q1211 q1138 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1307 q1308 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1310 := @Cash.Proof.left1 ℝ _ q892 q926 q1292 Cash.Proof.z q892 q1309 (@Cash.Proof.azr ℝ q5 q892)
                                                                   let q1311 := Cash.Proof.node q892 q1000
                                                                   have q1312 := @Cash.Proof.left0 ℝ _ q927 q1000 q1292 q892 q1311 q1310 (@Cash.Proof.aj ℝ q5 q892 q1000)
                                                                   let q1313 := Cash.Proof.node q1048 q1311
                                                                   have q1314 := @Cash.Proof.left1 ℝ _ q1048 q1049 q1292 q1311 q1313 q1312 (@Cash.Proof.aj ℝ q5 q1048 q1311)
                                                                   have q1315 := @Cash.Proof.cLeaf ℝ q5 q1068 (⟨204798976, 0, 0⟩) (⟨0, 204798976, 0⟩) rfl
                                                                   have q1316 := @Cash.Proof.left0 ℝ _ q1083 q1092 q1177 Cash.Proof.z q1092 q1315 (@Cash.Proof.azl ℝ q5 q1092)
                                                                   have q1317 := @Cash.Proof.both ℝ _ q1051 q1101 q1292 q1177 q1313 q1092 (Cash.Proof.node q1313 q1092) q1314 q1316 (@Cash.Proof.aj ℝ q5 q1313 q1092)
                                                                   have q1318 := @Cash.Proof.cLeaf ℝ q5 q897 (⟨0, 204798976, 0⟩) (⟨204798976, 0, 0⟩) rfl
                                                                   have q1319 := @Cash.Proof.right1 ℝ _ q1139 q1178 q907 Cash.Proof.z q1139 q1318 (@Cash.Proof.azr ℝ q5 q1139)
                                                                   let q1320 := Cash.Proof.node q1120 q1139
                                                                   have q1321 := @Cash.Proof.right1 ℝ _ q1120 q1288 q907 q1139 q1320 q1319 (@Cash.Proof.aj ℝ q5 q1120 q1139)
                                                                   let q1322 := Cash.Proof.node q1212 q9
                                                                   have q1323 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q9 q1212) (@Cash.Proof.aj ℝ q5 q1322 q1272)
                                                                   let q1324 := Cash.Proof.node q1322 q1272
                                                                   have q1325 := Cash.Proof.both _ _ _ _ _ _ _ q1321 q1323 (@Cash.Proof.aj ℝ q5 q1320 q1324)
                                                                   have q1326 := Cash.Proof.both _ _ _ _ _ _ _ q1317 q1325 (@Cash.Proof.aj ℝ _ _ _)
                                                                   let q1327 := Cash.Proof.node q1188 q891
                                                                   have q1328 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q891 q1188) (@Cash.Proof.aj ℝ q5 q1327 q1099)
                                                                   let q1329 := Cash.Proof.node q1327 q1099
                                                                   have q1330 := Cash.Proof.right1 _ _ _ _ _ q1328 (@Cash.Proof.aj ℝ q5 q1298 q1329)
                                                                   have q1331 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q1298 q1329) (Cash.Proof.node (Cash.Proof.node q1313 q1092) (Cash.Proof.node q1320 q1324))
                                                                   let q1332 := Cash.Proof.node q1219 q1056
                                                                   have q1333 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q1056 q1219) (@Cash.Proof.aj ℝ q5 q1332 q758)
                                                                   let q1334 := Cash.Proof.node q1332 q758
                                                                   have q1335 := Cash.Proof.left1 _ _ _ _ _ q1333 (@Cash.Proof.aj ℝ q5 q1058 q1334)
                                                                   have q1336 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q1303 q1107) (Cash.Proof.node q1058 q1334)
                                                                   have q1337 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q1107 q1303) q1335 q1336
                                                                   have q1338 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1330 q1326 q1331) q1337 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q1340 := @Cash.Proof.aLeaf ℝ q5 q63 (⟨1948790256, 0, 0⟩) (⟨0, 307198464, 0⟩) (⟨1641591792, 0, 0⟩) rfl
                                                                   let q1341 := Cash.Proof.leaf ⟨1641591792, 0, 0⟩ q63
                                                                   have q1342 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨96090123561662364310699632879, 0, 49999999⟩ Cash.Proof.eps) q1341
                                                                   let q1343 := Cash.Proof.node (Cash.Proof.leaf ⟨96090123561662364310699632879, 0, 49999999⟩ Cash.Proof.eps) q1341
                                                                   have q1344 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1340 q1342) (@Cash.Proof.aj ℝ q5 q1343 q132)
                                                                   have q1345 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q1343 q132) q164
                                                                   have q1346 := @Cash.Proof.left1 ℝ _ q198 (Cash.Proof.leaf ⟨0, 2, 0⟩ q205) q1188 Cash.Proof.z q198 q1145 (@Cash.Proof.azr ℝ q5 q198)
                                                                   have q1347 := @Cash.Proof.cLeaf ℝ q5 q549 (⟨2048, 0, 0⟩) (⟨0, 2048, 0⟩) rfl
                                                                   have q1348 := @Cash.Proof.left1 ℝ _ q716 q555 q891 Cash.Proof.z q716 q1347 (@Cash.Proof.azr ℝ q5 q716)
                                                                   let q1349 := Cash.Proof.node q716 q589
                                                                   have q1350 := @Cash.Proof.left0 ℝ _ q718 q589 q891 q716 q1349 q1348 (@Cash.Proof.aj ℝ q5 q716 q589)
                                                                   have q1351 := Cash.Proof.both _ _ _ _ _ _ _ q1346 q1350 (@Cash.Proof.aj ℝ q5 q198 q1349)
                                                                   have q1352 := @Cash.Proof.cLeaf ℝ q5 q627 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                                                   have q1353 := @Cash.Proof.cLeaf ℝ q5 q654 (⟨65536, 0, 0⟩) (⟨0, 65536, 0⟩) rfl
                                                                   have q1354 := @Cash.Proof.cLeaf ℝ q5 q668 (⟨409597952, 0, 0⟩) (⟨0, 409597952, 0⟩) rfl
                                                                   have q1355 := @Cash.Proof.both ℝ _ q660 q674 q994 q1082 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1353 q1354 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1356 := @Cash.Proof.both ℝ _ q633 q689 q1022 q1097 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1352 q1355 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1357 := @Cash.Proof.azr ℝ q5 (Cash.Proof.node q198 q1349)
                                                                   have q1358 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q1344 q1345) (Cash.Proof.both _ _ _ _ _ _ _ q1351 q1356 q1357) (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q1359 := @Cash.Proof.cLeaf ℝ q5 q580 (⟨0, 63999680000, 0⟩) (⟨63999680000, 0, 0⟩) rfl
                                                                   have q1360 := @Cash.Proof.right0 ℝ _ q756 q838 q590 Cash.Proof.z q838 q1359 (@Cash.Proof.azl ℝ q5 q838)
                                                                   let q1361 := Cash.Proof.node q838 q860
                                                                   have q1362 := @Cash.Proof.right0 ℝ _ q847 q860 q590 q838 q1361 q1360 (@Cash.Proof.aj ℝ q5 q838 q860)
                                                                   have q1363 := Cash.Proof.right0 _ _ _ _ _ q1362 (@Cash.Proof.aj ℝ q5 q1361 q1311)
                                                                   have q1364 := @Cash.Proof.cLeaf ℝ q5 q514 (⟨0, 127999360000, 0⟩) (⟨127999360000, 0, 0⟩) rfl
                                                                   have q1365 := @Cash.Proof.azr ℝ q5 (Cash.Proof.node q1361 q1311)
                                                                   have q1366 := @Cash.Proof.cLeaf ℝ q5 q546 (⟨0, 4096, 0⟩) (⟨4096, 0, 0⟩) rfl
                                                                   have q1367 := @Cash.Proof.right1 ℝ _ q1120 q1139 q556 Cash.Proof.z q1120 q1366 (@Cash.Proof.azr ℝ q5 q1120)
                                                                   have q1368 := @Cash.Proof.cLeaf ℝ q5 q570 (⟨0, 102399488, 0⟩) (⟨102399488, 0, 0⟩) rfl
                                                                   have q1369 := @Cash.Proof.right0 ℝ _ q1212 q9 q577 Cash.Proof.z q9 q1368 (@Cash.Proof.azl ℝ q5 q9)
                                                                   have q1370 := @Cash.Proof.right0 ℝ _ q1322 q1272 q577 q9 (Cash.Proof.node q9 q1272) q1369 (@Cash.Proof.aj ℝ q5 q9 q1272)
                                                                   have q1371 := @Cash.Proof.aj ℝ q5 q1120 (Cash.Proof.node q9 q1272)
                                                                   have q1372 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1363 q1364 q1365) (Cash.Proof.both _ _ _ _ _ _ _ q1367 q1370 q1371) (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q1373 := Cash.Proof.both _ _ _ _ _ _ _ q1358 q1372 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q1374 := @Cash.Proof.aLeaf ℝ q5 q123 (⟨0, 639996800000, 0⟩) (⟨0, 63999680000, 0⟩) (⟨0, 703996480000, 0⟩) rfl
                                                                   let q1375 := Cash.Proof.leaf ⟨0, 703996480000, 0⟩ q123
                                                                   have q1376 := Cash.Proof.right0 _ _ _ _ _ q1374 (@Cash.Proof.aj ℝ q5 q1375 q922)
                                                                   let q1377 := Cash.Proof.node q1093 q146
                                                                   have q1378 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q146 q1093) (@Cash.Proof.aj ℝ q5 q1377 q648)
                                                                   let q1379 := Cash.Proof.node q1377 q648
                                                                   have q1380 := Cash.Proof.left0 _ _ _ _ _ q1378 (@Cash.Proof.aj ℝ q5 q1379 q618)
                                                                   let q1381 := Cash.Proof.node q1375 q922
                                                                   let q1382 := Cash.Proof.node q1379 q618
                                                                   have q1383 := Cash.Proof.both _ _ _ _ _ _ _ q1376 q1380 (@Cash.Proof.aj ℝ q5 q1381 q1382)
                                                                   have q1384 := @Cash.Proof.aj ℝ q5 q1303 (Cash.Proof.node q1381 q1382)
                                                                   have q1385 := @Cash.Proof.aLeaf ℝ q5 q11 (⟨0, 131072, 0⟩) (⟨0, 68608, 0⟩) (⟨0, 199680, 0⟩) rfl
                                                                   have q1386 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2772574857056330685282, 0⟩) (⟨1, 0, 0⟩)
                                                                     (⟨0, 2772574857056330685281, 0⟩) rfl
                                                                   have q1387 := @Cash.Proof.aj ℝ q5 q840 (Cash.Proof.leaf ⟨0, 2772574857056330685281, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                   let q1388 := Cash.Proof.node q840 (Cash.Proof.leaf ⟨0, 2772574857056330685281, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                   have q1389 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q1386 q1387) (@Cash.Proof.aj ℝ q5 q1219 q1388)
                                                                   have q1390 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q1219 q1388) (Cash.Proof.node q758 q680)
                                                                   have q1391 := Cash.Proof.both _ _ _ _ _ _ _ q1389 (@Cash.Proof.ajs ℝ q5 q680 q758) q1390
                                                                   have q1392 := Cash.Proof.both _ _ _ _ _ _ _ q1385 q1391 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q1393 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q1383 q1384) q1392 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q1394 := Cash.Proof.both _ _ _ _ _ _ _ q1373 q1393 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q1398 := fun (q1396 : Cash.L.D q411 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q362) q380 q382 q410 _ _ _ _
                                                                     (@Cash.L.topD ℝ q5 q362) (Cash.L.posScaleD _ _ _ 1 q383 q384 q16) q406 q1396 rfl
                                                                   have q1399 := @Cash.L.unpackD ℝ q5 q411 Cash.Proof.Kind.ge (Cash.L.refute _ _ q1398)
                                                                   have q1400 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999995000000, 0, 0⟩) (⟨999995000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q408) (@Eq.refl Bool true)
                                                                   have q1401 := Cash.Proof.mLeaf _ _ _ (⟨0, 40, 0⟩) (⟨999995000000, 0, 0⟩) (⟨0, 39999800000000, 0⟩) q50 rfl
                                                                   let q1402 := Cash.Proof.leaf ⟨999995000000, 0, 0⟩ q408
                                                                   have q1403 := @Cash.Proof.aj ℝ q5 q1402 (Cash.Proof.leaf ⟨0, 39999800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                   have q1404 := Cash.Proof.hmul _ _ _ _ _ q1399 (@Cash.Proof.hpos ℝ q5 (⟨999995000000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q1400 q1401 q1403)
                                                                   let q1406 := Cash.Proof.pre (Cash.L.Lg q345) 1 Cash.Proof.eps
                                                                   let q1407 := Cash.Proof.node q584 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q1406) q517)
                                                                   have q1408 := @Cash.Proof.cLeaf ℝ q5 q583 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   let q1409 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1406
                                                                   have q1410 := Cash.Proof.left1 _ _ _ _ _ q421 (@Cash.Proof.azr ℝ q5 q1409)
                                                                   have q1411 := Cash.Proof.both _ _ _ _ _ _ _ q1408 q1410 (@Cash.Proof.azl ℝ q5 q1409)
                                                                   have q1412 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q347) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q121)
                                                                     (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q345) q87 (@Cash.Proof.aj ℝ q5 q584 q517) q1411
                                                                   have q1413 := @Cash.L.weaken ℝ _ q345 1 3 rfl (Cash.L.refute _ _ q442)
                                                                   have q1414 := @Cash.Proof.cLeaf ℝ q5 q583 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q1415 := @Cash.Proof.cLeaf ℝ q5 q1406 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q1416 := @Cash.Proof.cLeaf ℝ q5 q123 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q1417 := Cash.Proof.both _ _ _ _ _ _ _ q1415 q1416 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1418 := Cash.Proof.both _ _ _ _ _ _ _ q1414 q1417 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1420 := fun (q1405 : Cash.L.D q1407 3) => Cash.L.orClash _ _ _ _ q1412 q1413 (Cash.L.negD _ _ _ q1418 q1405)
                                                                   have q1421 := @Cash.L.unpackD ℝ q5 q1407 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1420)
                                                                   have q1422 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 31999840000, 0⟩) (⟨0, 31999840000, 0⟩) (@Cash.Proof.epsR ℝ q5 q583) rfl
                                                                   have q1423 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 31999840000, 0⟩) (⟨31999840000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q1406) rfl
                                                                   have q1424 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 31999840000, 0⟩) (⟨0, 31999840000, 0⟩) (@Cash.Proof.epsR ℝ q5 q123) rfl
                                                                   have q1425 := Cash.Proof.mulL _ _ _ _ _ _ q1423 q1424 (@Cash.Proof.aj ℝ _ _ _)
                                                                   let q1426 := Cash.Proof.leaf ⟨0, 31999840000, 0⟩ q583
                                                                   let q1427 := Cash.Proof.leaf ⟨31999840000, 0, 0⟩ q1406
                                                                   let q1428 := Cash.Proof.leaf ⟨0, 31999840000, 0⟩ q123
                                                                   have q1429 := @Cash.Proof.aj ℝ q5 q1426 (Cash.Proof.node q1427 q1428)
                                                                   have q1430 := Cash.Proof.heqMul _ _ _ q1421 (Cash.Proof.mulL _ _ _ _ _ _ q1422 q1425 q1429)
                                                                   have q1431 := @Cash.Proof.aLeaf ℝ q5 q957 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1432 := @Cash.Proof.cLeaf ℝ q5 q957 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   let q1433 := Cash.Proof.pre (Cash.L.Lg q966) 1 Cash.Proof.eps
                                                                   let q1434 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1433
                                                                   have q1435 := Cash.Proof.left0 _ _ _ _ _ q1432 (@Cash.Proof.azl ℝ q5 q1434)
                                                                   have q1436 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q956) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q966) q217 q1431 q1435
                                                                   have q1437 := @Cash.Proof.cLeaf ℝ q5 q1433 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q1438 := Cash.Proof.both _ _ _ _ _ _ _ q1432 q1437 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1439 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q957) rfl
                                                                   have q1440 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q1433) rfl
                                                                   have q1441 := Cash.Proof.mulL _ _ _ _ _ _ q1439 q1440 (@Cash.Proof.aj ℝ _ q960 _)
                                                                   have q1442 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q1441 (Cash.L.negD _ _ 4 q1438 (Cash.L.packD _ _ q1436))
                                                                   have q1443 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q960 (Cash.Proof.leaf ⟨0, 1, 1⟩ q1433)) Cash.Proof.Kind.eq q1442
                                                                   have q1444 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 65536, 0⟩) (⟨0, 65536, 0⟩) (@Cash.Proof.epsR ℝ q5 q957) rfl
                                                                   have q1445 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 65536, 0⟩) (⟨32768, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q1433) rfl
                                                                   have q1446 := Cash.Proof.mulL _ _ _ _ _ _ q1444 q1445 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q1447 := Cash.Proof.hadd _ _ _ _ _ q1430 (Cash.Proof.heqMul _ _ _ q1443 q1446) (@Cash.Proof.both ℝ _ q1426 _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ q1426 _)
                                                                     (@Cash.Proof.left0 ℝ _ q1427 q1428 _ _ _ (@Cash.Proof.aj ℝ _ q1427 _) (@Cash.Proof.aj ℝ _ _ q1428)) (@Cash.Proof.aj ℝ _ _ _))
                                                                   let q1448 := Cash.Proof.node q1427 (Cash.Proof.leaf ⟨32768, 0, 0⟩ q1433)
                                                                   let q1449 := Cash.Proof.node q1402 q1448
                                                                   have q1450 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q1402 q1448) (@Cash.Proof.aj ℝ q5 q1449 q1428)
                                                                   let q1451 := Cash.Proof.node q1449 q1428
                                                                   have q1452 := @Cash.Proof.aj ℝ q5 q1451 (Cash.Proof.leaf ⟨0, 39999800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                   let q1453 := Cash.Proof.leaf ⟨0, 65536, 0⟩ q957
                                                                   have q1454 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q1426 q1453) (Cash.Proof.node q1451 (Cash.Proof.leaf ⟨0, 39999800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                                   have q1455 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q1450 q1452) q1454
                                                                   have q1456 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q1404 q1447 q1455
                                                                   let q1458 := Cash.Proof.node (Cash.Proof.node q64 q496) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1263)
                                                                   have q1459 := Cash.Proof.preB q60 _ _ _ 624 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q1460 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1459 rfl
                                                                   have q1461 := @Cash.Proof.cLeaf ℝ q5 q495 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q1462 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q63) (Cash.Proof.leaf ⟨0, 1, 0⟩ q495) q64 q496 Cash.Proof.z Cash.Proof.z Cash.Proof.z q108 q1461
                                                                     (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1463 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1263)
                                                                   have q1464 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q491) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q62)
                                                                     (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q1261) q1460 (@Cash.Proof.ajs ℝ q5 q496 q64) (Cash.Proof.left0 _ _ _ _ _ q1462 q1463)
                                                                   have q1469 := Cash.Proof.preB q60 _ _ _ 78 78 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q1470 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1469 rfl
                                                                   have q1473 := fun (q1471 : Cash.L.D q154 6) => Cash.L.Product.conflict _ _ _ q152 _ _ _ (Cash.L.refute _ _ q470) (Cash.L.refute _ _ q470) q1471 rfl
                                                                   have q1475 := fun (q1468 : Cash.L.D q639 6) => Cash.L.Product.conflict _ _ _ q1470 _ _ _ (Cash.L.refute _ _ q1473) (Cash.L.refute _ _ q1473) q1468 rfl
                                                                   have q1477 := fun (q1467 : Cash.L.D q490 6) => Cash.L.Product.conflict _ _ _ q638 _ _ _ (Cash.L.refute _ _ q1475) (Cash.L.refute _ _ q1475) q1467 rfl
                                                                   have q1479 := fun (q1466 : Cash.L.D q491 6) => Cash.L.Product.conflict _ _ _ q489 _ _ _ (Cash.L.refute _ _ q1477) (Cash.L.refute _ _ q1477) q1466 rfl
                                                                   have q1481 := fun (q1465 : Cash.L.D q1261 6) => Cash.L.Product.conflict _ _ _ q1460 _ _ _ (Cash.L.refute _ _ q1479) (Cash.L.refute _ _ q454) q1465 rfl
                                                                   have q1482 := @Cash.L.weaken ℝ _ q1261 1 3 rfl (Cash.L.refute _ _ q1481)
                                                                   have q1483 := @Cash.Proof.cLeaf ℝ q5 q1263 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q1484 := @Cash.Proof.cLeaf ℝ q5 q495 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q1485 := @Cash.Proof.both ℝ _ q64 q496 (Cash.Proof.leaf ⟨0, 1, 0⟩ q63) (Cash.Proof.leaf ⟨0, 1, 0⟩ q495) Cash.Proof.z Cash.Proof.z Cash.Proof.z q110 q1484
                                                                     (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1486 := Cash.Proof.both _ _ _ _ _ _ _ q1485 q1483 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1488 := fun (q1457 : Cash.L.D q1458 3) => Cash.L.orClash _ _ _ _ q1464 q1482 (Cash.L.negD _ _ _ q1486 q1457)
                                                                   have q1489 := @Cash.L.unpackD ℝ q5 q1458 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1488)
                                                                   have q1490 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 3199984, 0⟩) (⟨3199984, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q1263) rfl
                                                                   have q1491 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3199984, 0⟩) (⟨0, 3199984, 0⟩) (@Cash.Proof.epsR ℝ q5 q63) rfl
                                                                   have q1492 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3199984, 0⟩) (⟨0, 3199984, 0⟩) (@Cash.Proof.epsR ℝ q5 q495) rfl
                                                                   let q1493 := Cash.Proof.leaf ⟨0, 3199984, 0⟩ q63
                                                                   let q1494 := Cash.Proof.leaf ⟨0, 3199984, 0⟩ q495
                                                                   have q1495 := Cash.Proof.mulL _ _ _ _ _ _ q1491 q1492 (@Cash.Proof.aj ℝ q5 q1493 q1494)
                                                                   let q1496 := Cash.Proof.leaf ⟨3199984, 0, 0⟩ q1263
                                                                   have q1497 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q1493 q1494) q1496
                                                                   have q1498 := Cash.Proof.heqMul _ _ _ q1489 (Cash.Proof.mulL _ _ _ _ _ _ q1495 q1490 q1497)
                                                                   have q1499 := @Cash.Proof.aLeaf ℝ q5 q763 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1500 := @Cash.Proof.cLeaf ℝ q5 q763 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1501 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1111)
                                                                   have q1502 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q762) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q775) q237 q1499
                                                                     (Cash.Proof.left0 _ _ _ _ _ q1500 q1501)
                                                                   have q1503 := @Cash.Proof.cLeaf ℝ q5 q1111 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q1504 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q763) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1111) (Cash.Proof.leaf ⟨2, 0, 0⟩ q763) (Cash.Proof.leaf
                                                                     ⟨0, 1, 0⟩ q1111) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1500 q1503 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1505 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q763) rfl
                                                                   have q1506 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q1111) rfl
                                                                   let q1507 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1111
                                                                   have q1508 := Cash.Proof.mulL _ _ _ _ _ _ q1505 q1506 (@Cash.Proof.aj ℝ q5 q764 q1507)
                                                                   have q1509 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q1508 (Cash.L.negD _ _ 4 q1504 (Cash.L.packD _ _ q1502))
                                                                   have q1510 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q764 q1507) Cash.Proof.Kind.eq q1509
                                                                   have q1511 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q5 q763) rfl
                                                                   have q1512 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1024, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q1111) rfl
                                                                   let q1513 := Cash.Proof.leaf ⟨0, 1024, 0⟩ q763
                                                                   let q1514 := Cash.Proof.leaf ⟨512, 0, 0⟩ q1111
                                                                   have q1515 := Cash.Proof.mulL _ _ _ _ _ _ q1511 q1512 (@Cash.Proof.aj ℝ q5 q1513 q1514)
                                                                   have q1516 := Cash.Proof.hadd _ _ _ _ _ q1498 (Cash.Proof.heqMul _ _ _ q1510 q1515) (@Cash.Proof.both ℝ _ _ q1496 q1513 q1514 _ _ _ (@Cash.Proof.aj ℝ _ _ q1513)
                                                                     (@Cash.Proof.aj ℝ _ q1496 q1514) (@Cash.Proof.aj ℝ _ _ _))
                                                                   let q1517 := Cash.Proof.node q1494 q1426
                                                                   have q1518 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q1426 q1494) (@Cash.Proof.aj ℝ q5 q1493 q1517)
                                                                   let q1519 := Cash.Proof.node q1493 q1517
                                                                   let q1520 := Cash.Proof.node q1513 q1453
                                                                   have q1521 := Cash.Proof.both _ _ _ _ _ _ _ q1518 (@Cash.Proof.ajs ℝ q5 q1453 q1513) (@Cash.Proof.aj ℝ q5 q1519 q1520)
                                                                   let q1522 := Cash.Proof.node q1496 q1514
                                                                   let q1523 := Cash.Proof.node q1449 q1522
                                                                   have q1524 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q1449 q1522) (@Cash.Proof.aj ℝ q5 q1523 q1428)
                                                                   let q1525 := Cash.Proof.node q1523 q1428
                                                                   have q1526 := @Cash.Proof.aj ℝ q5 q1525 (Cash.Proof.leaf ⟨0, 39999800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                   have q1527 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q1519 q1520) (Cash.Proof.node q1525 (Cash.Proof.leaf ⟨0, 39999800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                                   have q1528 := Cash.Proof.both _ _ _ _ _ _ _ q1521 (Cash.Proof.left0 _ _ _ _ _ q1524 q1526) q1527
                                                                   have q1529 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q1456 q1516 q1528
                                                                   have q1532 := fun (q1530 : Cash.L.D q424 3) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q362)
                                                                     (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q121) q420 q422 _ _ 4 _ (@Cash.L.topD ℝ q5 q362) (@Cash.L.topD ℝ q5 q121) (Cash.L.packD _ _ q418) q1530 rfl
                                                                   have q1533 := @Cash.L.unpackD ℝ q5 q424 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1532)
                                                                   have q1534 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 999995000000, 0⟩) (⟨0, 999995000000, 0⟩) (@Cash.Proof.epsR ℝ q5 q408) rfl
                                                                   have q1535 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 999995000000, 0⟩) (⟨999995000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q123) rfl
                                                                   let q1536 := Cash.Proof.leaf ⟨0, 999995000000, 0⟩ q408
                                                                   have q1537 := @Cash.Proof.aj ℝ q5 q1536 (Cash.Proof.leaf ⟨999995000000, 0, 0⟩ q123)
                                                                   have q1538 := Cash.Proof.heqMul _ _ _ q1533 (Cash.Proof.mulL _ _ _ _ _ _ q1534 q1535 q1537)
                                                                   have q1539 := @Cash.Proof.aLeaf ℝ q5 q1433 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1540 := @Cash.Proof.cLeaf ℝ q5 q1433 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1541 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q912)
                                                                   have q1542 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q966) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q910) q219 q1539
                                                                     (Cash.Proof.left0 _ _ _ _ _ q1540 q1541)
                                                                   have q1543 := @Cash.Proof.cLeaf ℝ q5 q912 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q1544 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1433) (Cash.Proof.leaf ⟨1, 0, 0⟩ q912) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1433) (Cash.Proof.leaf
                                                                     ⟨0, 1, 0⟩ q912) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1540 q1543 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1545 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q1433) rfl
                                                                   have q1546 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q912) rfl
                                                                   let q1547 := Cash.Proof.leaf ⟨0, 1, 1⟩ q912
                                                                   have q1548 := Cash.Proof.mulL _ _ _ _ _ _ q1545 q1546 (@Cash.Proof.aj ℝ q5 q1434 q1547)
                                                                   have q1549 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q1548 (Cash.L.negD _ _ 4 q1544 (Cash.L.packD _ _ q1542))
                                                                   have q1550 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q1434 q1547) Cash.Proof.Kind.eq q1549
                                                                   have q1551 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32768, 0⟩) (⟨0, 32768, 0⟩) (@Cash.Proof.epsR ℝ q5 q1433) rfl
                                                                   have q1552 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32768, 0⟩) (⟨16384, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q912) rfl
                                                                   let q1553 := Cash.Proof.leaf ⟨0, 32768, 0⟩ q1433
                                                                   let q1554 := Cash.Proof.leaf ⟨16384, 0, 0⟩ q912
                                                                   have q1555 := Cash.Proof.mulL _ _ _ _ _ _ q1551 q1552 (@Cash.Proof.aj ℝ q5 q1553 q1554)
                                                                   have q1556 := Cash.Proof.hadd _ _ _ _ _ q1538 (Cash.Proof.heqMul _ _ _ q1550 q1555) (@Cash.Proof.both ℝ _ q1536 _ q1553 q1554 _ _ _ (@Cash.Proof.aj ℝ _ q1536 q1553)
                                                                     (@Cash.Proof.aj ℝ _ _ q1554) (@Cash.Proof.aj ℝ _ _ _))
                                                                   let q1557 := Cash.Proof.pre (Cash.L.Lg q783) 1 Cash.Proof.eps
                                                                   have q1558 := @Cash.Proof.aLeaf ℝ q5 q1557 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1559 := @Cash.Proof.cLeaf ℝ q5 q1557 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   let q1560 := Cash.Proof.pre (Cash.L.Lg q785) 1 Cash.Proof.eps
                                                                   let q1561 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1560
                                                                   have q1562 := Cash.Proof.left1 _ _ _ _ _ q1559 (@Cash.Proof.azr ℝ q5 q1561)
                                                                   have q1563 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q783) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q785) q251 q1558 q1562
                                                                   have q1564 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q1560) (@Eq.refl Bool true)
                                                                   have q1565 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨32, 0, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ q5 q1557) (@Eq.refl Bool true)
                                                                   let q1566 := Cash.Proof.leaf ⟨32, 0, 0⟩ q1560
                                                                   let q1567 := Cash.Proof.leaf ⟨0, 64, 0⟩ q1557
                                                                   have q1568 := Cash.Proof.mulL _ _ _ _ _ _ q1564 q1565 (@Cash.Proof.aj ℝ q5 q1566 q1567)
                                                                   have q1569 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1563)) q1568
                                                                   have q1570 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1556 q1569 (@Cash.Proof.right0 ℝ _ q1566 q1567 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q1566 _ _
                                                                     (@Cash.Proof.aj ℝ _ _ q1566) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q1567))
                                                                   let q1572 := Cash.Proof.node q127 (Cash.Proof.node q517 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1085))
                                                                   have q1573 := @Cash.Proof.cLeaf ℝ q5 q126 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q1574 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1085)
                                                                   have q1575 := Cash.Proof.both _ _ _ _ _ _ _ q1573 (Cash.Proof.left0 _ _ _ _ _ q421 q1574) q1574
                                                                   have q1576 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q122) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q121)
                                                                     (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q357) q72 (@Cash.Proof.aj ℝ q5 q127 q517) q1575
                                                                   have q1577 := @Cash.L.weaken ℝ _ q357 1 3 rfl (Cash.L.refute _ _ q430)
                                                                   have q1578 := @Cash.Proof.cLeaf ℝ q5 q126 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q1579 := @Cash.Proof.cLeaf ℝ q5 q1085 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q1580 := @Cash.Proof.both ℝ _ q517 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1085) q423 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1085) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1416 q1579
                                                                     (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1581 := Cash.Proof.both _ _ _ _ _ _ _ q1578 q1580 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1583 := fun (q1571 : Cash.L.D q1572 3) => Cash.L.orClash _ _ _ _ q1576 q1577 (Cash.L.negD _ _ _ q1581 q1571)
                                                                   have q1584 := @Cash.L.unpackD ℝ q5 q1572 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1583)
                                                                   have q1585 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 255998720000, 0⟩) (⟨0, 255998720000, 0⟩) (@Cash.Proof.epsR ℝ q5 q126) rfl
                                                                   have q1586 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 255998720000, 0⟩) (⟨0, 255998720000, 0⟩) (@Cash.Proof.epsR ℝ q5 q123) rfl
                                                                   have q1587 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 255998720000, 0⟩) (⟨255998720000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q1085) rfl
                                                                   let q1588 := Cash.Proof.leaf ⟨0, 255998720000, 0⟩ q123
                                                                   let q1589 := Cash.Proof.leaf ⟨255998720000, 0, 0⟩ q1085
                                                                   have q1590 := Cash.Proof.mulL _ _ _ _ _ _ q1586 q1587 (@Cash.Proof.aj ℝ q5 q1588 q1589)
                                                                   let q1591 := Cash.Proof.leaf ⟨0, 255998720000, 0⟩ q126
                                                                   have q1592 := @Cash.Proof.aj ℝ q5 q1591 (Cash.Proof.node q1588 q1589)
                                                                   have q1593 := Cash.Proof.heqMul _ _ _ q1584 (Cash.Proof.mulL _ _ _ _ _ _ q1585 q1590 q1592)
                                                                   let q1595 := Cash.Proof.pre (Cash.L.Lg q341) 1 Cash.Proof.eps
                                                                   let q1596 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1595
                                                                   let q1597 := Cash.Proof.node (Cash.Proof.node q517 (Cash.Proof.leaf ⟨0, 1, 0⟩ q137)) q1596
                                                                   have q1598 := @Cash.Proof.cLeaf ℝ q5 q1595 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   let q1599 := Cash.Proof.leaf ⟨1, 0, 0⟩ q137
                                                                   have q1600 := Cash.Proof.left0 _ _ _ _ _ q421 (@Cash.Proof.azl ℝ q5 q1599)
                                                                   have q1601 := Cash.Proof.both _ _ _ _ _ _ _ q1600 q1598 (@Cash.Proof.azr ℝ q5 q1599)
                                                                   have q1602 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q341) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q121)
                                                                     (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q135) q95 (@Cash.Proof.ajs ℝ q5 q1596 q517) q1601
                                                                   have q1603 := @Cash.L.weaken ℝ _ q135 1 3 rfl (Cash.L.refute _ _ q448)
                                                                   have q1604 := @Cash.Proof.cLeaf ℝ q5 q1595 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q1605 := @Cash.Proof.cLeaf ℝ q5 q137 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q1606 := @Cash.Proof.both ℝ _ q517 (Cash.Proof.leaf ⟨0, 1, 0⟩ q137) q423 q1599 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1416 q1605 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1607 := Cash.Proof.both _ _ _ _ _ _ _ q1606 q1604 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1609 := fun (q1594 : Cash.L.D q1597 3) => Cash.L.orClash _ _ _ _ q1602 q1603 (Cash.L.negD _ _ _ q1607 q1594)
                                                                   have q1610 := @Cash.L.unpackD ℝ q5 q1597 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1609)
                                                                   have q1611 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 7999960000, 0⟩) (⟨0, 7999960000, 0⟩) (@Cash.Proof.epsR ℝ q5 q1595) rfl
                                                                   have q1612 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 7999960000, 0⟩) (⟨0, 7999960000, 0⟩) (@Cash.Proof.epsR ℝ q5 q123) rfl
                                                                   have q1613 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 7999960000, 0⟩) (⟨7999960000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q137) rfl
                                                                   let q1614 := Cash.Proof.leaf ⟨0, 7999960000, 0⟩ q123
                                                                   let q1615 := Cash.Proof.leaf ⟨7999960000, 0, 0⟩ q137
                                                                   have q1616 := Cash.Proof.mulL _ _ _ _ _ _ q1612 q1613 (@Cash.Proof.aj ℝ q5 q1614 q1615)
                                                                   let q1617 := Cash.Proof.leaf ⟨0, 7999960000, 0⟩ q1595
                                                                   have q1618 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q1614 q1615) q1617
                                                                   have q1619 := Cash.Proof.heqMul _ _ _ q1610 (Cash.Proof.mulL _ _ _ _ _ _ q1616 q1611 q1618)
                                                                   have q1620 := @Cash.Proof.aLeaf ℝ q5 q123 (⟨0, 255998720000, 0⟩) (⟨0, 7999960000, 0⟩) (⟨0, 263998680000, 0⟩) rfl
                                                                   let q1621 := Cash.Proof.leaf ⟨0, 263998680000, 0⟩ q123
                                                                   let q1622 := Cash.Proof.node q1589 q1615
                                                                   have q1623 := Cash.Proof.both _ _ _ _ _ _ _ q1620 (@Cash.Proof.aj ℝ q5 q1589 q1615) (@Cash.Proof.aj ℝ q5 q1621 q1622)
                                                                   let q1624 := Cash.Proof.node q1621 q1622
                                                                   have q1625 := Cash.Proof.right0 _ _ _ _ _ q1623 (@Cash.Proof.aj ℝ q5 q1624 q1617)
                                                                   have q1626 := @Cash.Proof.aj ℝ q5 q1591 (Cash.Proof.node q1624 q1617)
                                                                   have q1627 := Cash.Proof.hadd _ _ _ _ _ q1593 q1619 (Cash.Proof.left1 _ _ _ _ _ q1625 q1626)
                                                                   have q1628 := @Cash.Proof.aLeaf ℝ q5 q158 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1629 := @Cash.Proof.cLeaf ℝ q5 q158 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1630 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q640)
                                                                   have q1631 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q154) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q639) q1470 q1628
                                                                     (Cash.Proof.left0 _ _ _ _ _ q1629 q1630)
                                                                   have q1632 := @Cash.Proof.cLeaf ℝ q5 q640 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q1633 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q158) (Cash.Proof.leaf ⟨1, 0, 0⟩ q640) (Cash.Proof.leaf ⟨2, 0, 0⟩ q158) (Cash.Proof.leaf
                                                                     ⟨0, 1, 0⟩ q640) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1629 q1632 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1634 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q158) rfl
                                                                   have q1635 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q640) rfl
                                                                   let q1636 := Cash.Proof.leaf ⟨0, 1, 1⟩ q640
                                                                   have q1637 := Cash.Proof.mulL _ _ _ _ _ _ q1634 q1635 (@Cash.Proof.aj ℝ q5 q159 q1636)
                                                                   have q1638 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q1637 (Cash.L.negD _ _ 4 q1633 (Cash.L.packD _ _ q1631))
                                                                   have q1639 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q159 q1636) Cash.Proof.Kind.eq q1638
                                                                   have q1640 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 25599872, 0⟩) (⟨0, 25599872, 0⟩) (@Cash.Proof.epsR ℝ q5 q158) rfl
                                                                   have q1641 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 25599872, 0⟩) (⟨12799936, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q640) rfl
                                                                   let q1642 := Cash.Proof.leaf ⟨0, 25599872, 0⟩ q158
                                                                   let q1643 := Cash.Proof.leaf ⟨12799936, 0, 0⟩ q640
                                                                   have q1644 := Cash.Proof.mulL _ _ _ _ _ _ q1640 q1641 (@Cash.Proof.aj ℝ q5 q1642 q1643)
                                                                   let q1645 := Cash.Proof.node q1622 q1643
                                                                   have q1646 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q1622 q1643) (@Cash.Proof.aj ℝ q5 q1621 q1645)
                                                                   let q1647 := Cash.Proof.node q1621 q1645
                                                                   have q1648 := Cash.Proof.left0 _ _ _ _ _ q1646 (@Cash.Proof.aj ℝ q5 q1647 q1617)
                                                                   let q1649 := Cash.Proof.node q1591 q1642
                                                                   have q1650 := @Cash.Proof.aj ℝ q5 q1649 (Cash.Proof.node q1647 q1617)
                                                                   have q1651 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q1591 q1642) q1648 q1650
                                                                   have q1652 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1627 (Cash.Proof.heqMul _ _ _ q1639 q1644) q1651
                                                                   have q1653 := Cash.Proof.preB q60 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q1654 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1653 rfl
                                                                   let q1655 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 2500 Cash.Proof.eps)
                                                                   let q1656 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q60 5000 Cash.Proof.eps)
                                                                   let q1657 := Cash.Proof.pre (Cash.L.Lg q1655) 1 Cash.Proof.eps
                                                                   have q1658 := @Cash.Proof.aLeaf ℝ q5 q1657 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1659 := @Cash.Proof.cLeaf ℝ q5 q1657 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   let q1660 := Cash.Proof.pre (Cash.L.Lg q1656) 1 Cash.Proof.eps
                                                                   let q1661 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1660
                                                                   have q1662 := Cash.Proof.left1 _ _ _ _ _ q1659 (@Cash.Proof.azr ℝ q5 q1661)
                                                                   have q1663 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q1655) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q1656) q1654 q1658 q1662
                                                                   have q1664 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨399998, 0, 0⟩) (⟨399998, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q1660) (@Eq.refl Bool true)
                                                                   have q1665 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨399998, 0, 0⟩) (⟨0, 799996, 0⟩) (@Cash.Proof.epsR ℝ q5 q1657) (@Eq.refl Bool true)
                                                                   let q1666 := Cash.Proof.leaf ⟨399998, 0, 0⟩ q1660
                                                                   let q1667 := Cash.Proof.leaf ⟨0, 799996, 0⟩ q1657
                                                                   have q1668 := Cash.Proof.mulL _ _ _ _ _ _ q1664 q1665 (@Cash.Proof.aj ℝ q5 q1666 q1667)
                                                                   have q1669 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1663)) q1668
                                                                   let q1670 := Cash.Proof.node q1645 q1666
                                                                   have q1671 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q1645 q1666) (@Cash.Proof.aj ℝ q5 q1621 q1670)
                                                                   let q1672 := Cash.Proof.node q1621 q1670
                                                                   let q1673 := Cash.Proof.node q1617 q1667
                                                                   have q1674 := Cash.Proof.both _ _ _ _ _ _ _ q1671 (@Cash.Proof.aj ℝ q5 q1617 q1667) (@Cash.Proof.aj ℝ q5 q1672 q1673)
                                                                   have q1675 := @Cash.Proof.aj ℝ q5 q1649 (Cash.Proof.node q1672 q1673)
                                                                   have q1676 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1652 q1669 (Cash.Proof.left1 _ _ _ _ _ q1674 q1675)
                                                                   let q1677 := Cash.Proof.pre (Cash.L.Lg q779) 1 Cash.Proof.eps
                                                                   have q1678 := @Cash.Proof.aLeaf ℝ q5 q1677 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1679 := @Cash.Proof.cLeaf ℝ q5 q1677 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1680 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q189)
                                                                   have q1681 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q779) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q185) q245 q1678
                                                                     (Cash.Proof.left1 _ _ _ _ _ q1679 q1680)
                                                                   have q1682 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q189) rfl
                                                                   have q1683 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨128, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q5 q1677) (@Eq.refl Bool true)
                                                                   let q1684 := Cash.Proof.leaf ⟨128, 0, 0⟩ q189
                                                                   let q1685 := Cash.Proof.leaf ⟨0, 256, 0⟩ q1677
                                                                   have q1686 := Cash.Proof.mulL _ _ _ _ _ _ q1682 q1683 (@Cash.Proof.aj ℝ q5 q1684 q1685)
                                                                   have q1687 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1681)) q1686
                                                                   have q1688 := @Cash.Proof.aLeaf ℝ q5 q1406 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1689 := @Cash.Proof.cLeaf ℝ q5 q1406 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   let q1690 := Cash.Proof.pre (Cash.L.Lg q343) 1 Cash.Proof.eps
                                                                   let q1691 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1690
                                                                   have q1692 := Cash.Proof.left0 _ _ _ _ _ q1689 (@Cash.Proof.azl ℝ q5 q1691)
                                                                   have q1693 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q345) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q343) q90 q1688 q1692
                                                                   have q1694 := @Cash.Proof.cLeaf ℝ q5 q1690 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q1695 := Cash.Proof.both _ _ _ _ _ _ _ q1689 q1694 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1696 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q1406) rfl
                                                                   have q1697 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q1690) rfl
                                                                   have q1698 := Cash.Proof.mulL _ _ _ _ _ _ q1696 q1697 (@Cash.Proof.aj ℝ _ q1409 _)
                                                                   have q1699 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q1698 (Cash.L.negD _ _ 4 q1695 (Cash.L.packD _ _ q1693))
                                                                   have q1700 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q1409 (Cash.Proof.leaf ⟨0, 1, 1⟩ q1690)) Cash.Proof.Kind.eq q1699
                                                                   have q1701 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 31999840000, 0⟩) (⟨0, 31999840000, 0⟩) (@Cash.Proof.epsR ℝ q5 q1406) rfl
                                                                   have q1702 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 31999840000, 0⟩) (⟨15999920000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q1690) rfl
                                                                   have q1703 := Cash.Proof.mulL _ _ _ _ _ _ q1701 q1702 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q1704 := Cash.Proof.hadd _ _ _ _ _ q1687 (Cash.Proof.heqMul _ _ _ q1700 q1703) (@Cash.Proof.left0 ℝ _ q1684 q1685 _ _ _ (@Cash.Proof.right1 ℝ _ _ _ q1684 _ _
                                                                     (@Cash.Proof.aj ℝ _ q1684 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q1685))
                                                                   have q1705 := @Cash.Proof.cLeaf ℝ q5 q208 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q1706 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (Real.log q207⁻¹)) q1705
                                                                   have q1707 := @Cash.Proof.cLeaf ℝ q5 q854 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q1708 := @Cash.Proof.normNeg ℝ _ (Real.log q207) q855 (Cash.Proof.leaf ⟨0, 1, 0⟩ q854) (@Cash.Proof.normAtom ℝ q5 (Real.log q207)) q1707
                                                                   have q1709 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q854) q209
                                                                   have q1710 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q1708 q1706 q1709) (And.right (And.right (Cash.L.Rules.inv q207)))
                                                                   have q1711 := @Cash.Proof.cLeaf ℝ q5 q854 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q1712 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q854) q209 q855 q288 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1711 q282 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1713 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q855 q288) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q1712 (Cash.L.packD _ _ q1710))
                                                                   have q1714 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q854) rfl
                                                                   have q1715 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q208) rfl
                                                                   let q1716 := Cash.Proof.leaf ⟨0, 2, 0⟩ q854
                                                                   let q1717 := Cash.Proof.leaf ⟨0, 2, 0⟩ q208
                                                                   have q1718 := Cash.Proof.mulL _ _ _ _ _ _ q1714 q1715 (@Cash.Proof.aj ℝ q5 q1716 q1717)
                                                                   let q1719 := Cash.Proof.node q1684 (Cash.Proof.leaf ⟨15999920000, 0, 0⟩ q1690)
                                                                   let q1720 := Cash.Proof.leaf ⟨0, 31999840000, 0⟩ q1406
                                                                   let q1721 := Cash.Proof.node q1719 q1717
                                                                   have q1722 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q1719 q1717) (@Cash.Proof.aj ℝ q5 q1720 q1721)
                                                                   let q1723 := Cash.Proof.node q1720 q1721
                                                                   have q1724 := Cash.Proof.left0 _ _ _ _ _ q1722 (@Cash.Proof.aj ℝ q5 q1723 q1685)
                                                                   have q1725 := @Cash.Proof.aj ℝ q5 q1716 (Cash.Proof.node q1723 q1685)
                                                                   have q1726 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1704 (Cash.Proof.heqMul _ _ _ q1713 q1718) (Cash.Proof.right1 _ _ _ _ _ q1724 q1725)
                                                                   let q1727 := Cash.Proof.node q1670 q1721
                                                                   have q1728 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q1670 q1721) (@Cash.Proof.aj ℝ q5 q1621 q1727)
                                                                   let q1729 := Cash.Proof.node q1621 q1727
                                                                   have q1730 := Cash.Proof.right1 _ _ _ _ _ q1728 (@Cash.Proof.aj ℝ q5 q1720 q1729)
                                                                   let q1731 := Cash.Proof.node q1720 q1729
                                                                   let q1732 := Cash.Proof.node q1685 q1673
                                                                   have q1733 := Cash.Proof.both _ _ _ _ _ _ _ q1730 (@Cash.Proof.ajs ℝ q5 q1673 q1685) (@Cash.Proof.aj ℝ q5 q1731 q1732)
                                                                   let q1734 := Cash.Proof.node q1649 q1716
                                                                   have q1735 := @Cash.Proof.aj ℝ q5 q1734 (Cash.Proof.node q1731 q1732)
                                                                   have q1736 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q1649 q1716) q1733 q1735
                                                                   have q1737 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q1676 q1726 q1736
                                                                   have q1738 := @Cash.Proof.aLeaf ℝ q5 q123 (⟨999995000000, 0, 0⟩) (⟨0, 263998680000, 0⟩) (⟨735996320000, 0, 0⟩) rfl
                                                                   let q1739 := Cash.Proof.leaf ⟨735996320000, 0, 0⟩ q123
                                                                   have q1740 := Cash.Proof.left0 _ _ _ _ _ q1738 (@Cash.Proof.aj ℝ q5 q1739 q1554)
                                                                   let q1741 := Cash.Proof.node q1739 q1554
                                                                   have q1742 := Cash.Proof.left0 _ _ _ _ _ q1740 (@Cash.Proof.aj ℝ q5 q1741 q1566)
                                                                   let q1743 := Cash.Proof.node q1741 q1566
                                                                   have q1744 := Cash.Proof.right0 _ _ _ _ _ q1742 (@Cash.Proof.aj ℝ q5 q1743 q1727)
                                                                   let q1745 := Cash.Proof.node q1720 q1553
                                                                   have q1746 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q1553 q1720) (@Cash.Proof.aj ℝ q5 q1536 q1745)
                                                                   let q1747 := Cash.Proof.node q1536 q1745
                                                                   let q1748 := Cash.Proof.node q1743 q1727
                                                                   have q1749 := Cash.Proof.both _ _ _ _ _ _ _ q1746 q1744 (@Cash.Proof.aj ℝ q5 q1747 q1748)
                                                                   let q1750 := Cash.Proof.node q1567 q1685
                                                                   have q1751 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q1567 q1685) (@Cash.Proof.aj ℝ q5 q1750 q1673)
                                                                   let q1752 := Cash.Proof.node q1747 q1748
                                                                   let q1753 := Cash.Proof.node q1750 q1673
                                                                   have q1754 := Cash.Proof.both _ _ _ _ _ _ _ q1749 q1751 (@Cash.Proof.aj ℝ q5 q1752 q1753)
                                                                   have q1755 := @Cash.Proof.aj ℝ q5 q1734 (Cash.Proof.node q1752 q1753)
                                                                   have q1756 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q1570 q1737 (Cash.Proof.right1 _ _ _ _ _ q1754 q1755)
                                                                   let q1757 := Cash.Proof.node q1493 q1591
                                                                   have q1758 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q1493 q1591) (@Cash.Proof.aj ℝ q5 q1757 q1642)
                                                                   let q1759 := Cash.Proof.node q1757 q1642
                                                                   have q1760 := Cash.Proof.left0 _ _ _ _ _ q1758 (@Cash.Proof.aj ℝ q5 q1759 q1517)
                                                                   let q1761 := Cash.Proof.node q1513 q1716
                                                                   have q1762 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q1513 q1716) (@Cash.Proof.aj ℝ q5 q1761 q1453)
                                                                   have q1763 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q1759 q1517) (Cash.Proof.node q1761 q1453)
                                                                   have q1764 := @Cash.Proof.cLeaf ℝ q5 q408 (⟨999995000000, 0, 0⟩) (⟨0, 999995000000, 0⟩) rfl
                                                                   have q1765 := @Cash.Proof.cLeaf ℝ q5 q1406 (⟨31999840000, 0, 0⟩) (⟨0, 31999840000, 0⟩) rfl
                                                                   have q1766 := @Cash.Proof.cLeaf ℝ q5 q1433 (⟨32768, 0, 0⟩) (⟨0, 32768, 0⟩) rfl
                                                                   have q1767 := Cash.Proof.both _ _ _ _ _ _ _ q1765 q1766 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1768 := Cash.Proof.both _ _ _ _ _ _ _ q1764 q1767 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1769 := @Cash.Proof.left0 ℝ _ q1449 q1522 q1747 Cash.Proof.z q1522 q1768 (@Cash.Proof.azl ℝ q5 q1522)
                                                                   have q1770 := @Cash.Proof.aLeaf ℝ q5 q123 (⟨0, 31999840000, 0⟩) (⟨735996320000, 0, 0⟩) (⟨703996480000, 0, 0⟩) rfl
                                                                   let q1771 := Cash.Proof.leaf ⟨703996480000, 0, 0⟩ q123
                                                                   have q1772 := Cash.Proof.right0 _ _ _ _ _ q1770 (@Cash.Proof.aj ℝ q5 q1771 q1554)
                                                                   let q1773 := Cash.Proof.node q1771 q1554
                                                                   have q1774 := Cash.Proof.right0 _ _ _ _ _ q1772 (@Cash.Proof.aj ℝ q5 q1773 q1566)
                                                                   let q1775 := Cash.Proof.node q1773 q1566
                                                                   have q1776 := Cash.Proof.right0 _ _ _ _ _ q1774 (@Cash.Proof.aj ℝ q5 q1775 q1727)
                                                                   have q1777 := Cash.Proof.both _ _ _ _ _ _ _ q1769 q1776 (@Cash.Proof.aj ℝ _ q1522 _)
                                                                   have q1778 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 39999800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1753
                                                                   have q1779 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q1522 (Cash.Proof.node q1775 q1727)) (Cash.Proof.node q1753 (Cash.Proof.leaf ⟨0, 39999800000000, 0⟩ (Cash.Proof.pre
                                                                     (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                                   have q1780 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1760 q1762 q1763) (Cash.Proof.both _ _ _ _ _ _ _ q1777 q1778 q1779) (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q1781 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q1529 q1756 q1780
                                                                   let q1783 := Cash.Proof.node q193 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q1557) q35)
                                                                   have q1784 := @Cash.Proof.cLeaf ℝ q5 q192 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   let q1785 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1557
                                                                   have q1786 := Cash.Proof.left1 _ _ _ _ _ q38 (@Cash.Proof.azr ℝ q5 q1785)
                                                                   have q1787 := Cash.Proof.both _ _ _ _ _ _ _ q1784 q1786 (@Cash.Proof.azl ℝ q5 q1785)
                                                                   have q1788 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q186) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q10)
                                                                     (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q783) q248 (@Cash.Proof.aj ℝ q5 q193 q35) q1787
                                                                   have q1789 := @Cash.Proof.cLeaf ℝ q5 q192 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q1790 := @Cash.Proof.cLeaf ℝ q5 q1557 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q1791 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q1557) q35 q1785 q12 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1790 q880 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1792 := Cash.Proof.both _ _ _ _ _ _ _ q1789 q1791 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1794 := fun (q1782 : Cash.L.D q1783 3) => Cash.L.orClash _ _ _ _ q1788 (Cash.L.refute _ _ q816) (Cash.L.negD _ _ _ q1792 q1782)
                                                                   have q1795 := @Cash.L.unpackD ℝ q5 q1783 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1794)
                                                                   have q1796 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ q5 q192) rfl
                                                                   have q1797 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q1557) rfl
                                                                   have q1798 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ q5 q11) rfl
                                                                   let q1799 := Cash.Proof.leaf ⟨64, 0, 0⟩ q1557
                                                                   let q1800 := Cash.Proof.leaf ⟨0, 64, 0⟩ q11
                                                                   have q1801 := Cash.Proof.mulL _ _ _ _ _ _ q1797 q1798 (@Cash.Proof.aj ℝ q5 q1799 q1800)
                                                                   let q1802 := Cash.Proof.leaf ⟨0, 64, 0⟩ q192
                                                                   have q1803 := @Cash.Proof.aj ℝ q5 q1802 (Cash.Proof.node q1799 q1800)
                                                                   have q1804 := Cash.Proof.heqMul _ _ _ q1795 (Cash.Proof.mulL _ _ _ _ _ _ q1796 q1801 q1803)
                                                                   let q1806 := Cash.Proof.pre q60 10000 Cash.Proof.eps
                                                                   let q1807 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1806
                                                                   let q1808 := Cash.Proof.pre (Cash.L.Lg q1807) 1 Cash.Proof.eps
                                                                   let q1809 := Cash.Proof.node q35 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1808)
                                                                   have q1810 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre p.L 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q1811 := @Cash.Proof.left1 ℝ _ q1807 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre p.L 1 Cash.Proof.eps)) q10 Cash.Proof.z q1807 q1810 (@Cash.Proof.azr ℝ q5 q1807)
                                                                   have q1813 := Cash.Proof.preB q60 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q1814 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1813 rfl
                                                                   have q1817 := Cash.Proof.preB q60 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                                                   have q1818 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1817 rfl
                                                                   have q1821 := fun (q1819 : Cash.L.D q1262 6) => Cash.L.Product.conflict _ _ _ q1260 _ _ _ (Cash.L.refute _ _ q1481) (Cash.L.refute _ _ q1481) q1819 rfl
                                                                   have q1823 := fun (q1816 : Cash.L.D q1655 6) => Cash.L.Product.conflict _ _ _ q1818 _ _ _ (Cash.L.refute _ _ q1821) (Cash.L.refute _ _ q1821) q1816 rfl
                                                                   have q1825 := fun (q1815 : Cash.L.D q1656 6) => Cash.L.Product.conflict _ _ _ q1654 _ _ _ (Cash.L.refute _ _ q1823) (Cash.L.refute _ _ q1823) q1815 rfl
                                                                   have q1827 := fun (q1812 : Cash.L.D q1807 6) => Cash.L.Product.conflict _ _ _ q1814 _ _ _ (Cash.L.refute _ _ q1825) (Cash.L.refute _ _ q1825) q1812 rfl
                                                                   have q1828 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q5 q60)
                                                                   have q1829 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1828 q335) q331
                                                                   have q1830 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1829 q327) (@Cash.Proof.normAtom ℝ q5 q60) q323
                                                                   have q1831 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1830 q319) (@Cash.Proof.normAtom ℝ q5 q60) q315
                                                                   have q1832 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1831 q311) (@Cash.Proof.normAtom ℝ q5 q60) q302
                                                                   have q1833 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1832 q152) q1470
                                                                   have q1834 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1833 q638) q489
                                                                   have q1835 := Cash.Proof.powSucc _ _ _ _ _ q1834 (@Cash.Proof.normAtom ℝ q5 q60) q1460
                                                                   have q1836 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1835 q1260) q1818
                                                                   have q1837 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1836 q1654) q1814
                                                                   have q1838 := @Cash.Proof.cLeaf ℝ q5 q1806 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q1839 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 p.L) (Cash.Proof.normNeg _ _ _ q1837 q1838) (@Cash.Proof.ajs ℝ _ q10 _)
                                                                   have q1840 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q1839 (Stage.gap_A p)
                                                                   have q1841 := @Cash.Proof.cLeaf ℝ q5 q1806 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q1842 := Cash.Proof.both _ _ _ _ _ _ _ q1841 q30 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1843 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1808)
                                                                   have q1844 := @Cash.Proof.cLeaf ℝ q5 q1808 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q1845 := Cash.Proof.both _ _ _ _ _ _ _ q880 q1844 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1847 := fun (q1805 : Cash.L.D q1809 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q1807)
                                                                     (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q10) q1811 (Cash.Proof.left0 _ _ _ _ _ q38 q1843) _ _ 6 1 (Cash.L.refute _ _ q1827) (@Cash.L.topD ℝ q5 q10)
                                                                     (Cash.L.negD _ _ 5 q1842 (Cash.L.packD _ _ q1840)) (Cash.L.negD _ _ _ q1845 q1805) (@Eq.refl Bool true)
                                                                   have q1848 := @Cash.L.unpackD ℝ q5 q1809 Cash.Proof.Kind.ge (Cash.L.refute _ _ q1847)
                                                                   have q1849 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨199999, 0, 0⟩) (⟨199999, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q11) rfl
                                                                   have q1850 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨199999, 0, 0⟩) (⟨0, 199999, 0⟩) (@Cash.Proof.epsR ℝ q5 q1808) rfl
                                                                   have q1851 := Cash.Proof.mulL _ _ _ _ _ _ q1849 q1850 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q1852 := Cash.Proof.hmul _ _ _ _ _ q1848 (@Cash.Proof.hpos ℝ q5 (⟨199999, 0, 0⟩) rfl) q1851
                                                                   let q1854 := Cash.Proof.node q1115 (Cash.Proof.node q35 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1677))
                                                                   have q1855 := @Cash.Proof.cLeaf ℝ q5 q1114 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q1856 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1677)
                                                                   have q1857 := Cash.Proof.both _ _ _ _ _ _ _ q1855 (Cash.Proof.left0 _ _ _ _ _ q38 q1856) q1856
                                                                   have q1858 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q777) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q10)
                                                                     (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q779) q242 (@Cash.Proof.aj ℝ q5 q1115 q35) q1857
                                                                   have q1859 := @Cash.Proof.cLeaf ℝ q5 q1114 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q1860 := @Cash.Proof.cLeaf ℝ q5 q1677 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q1861 := @Cash.Proof.both ℝ _ q35 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1677) q12 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1677) Cash.Proof.z Cash.Proof.z Cash.Proof.z q880 q1860
                                                                     (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1862 := Cash.Proof.both _ _ _ _ _ _ _ q1859 q1861 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1864 := fun (q1853 : Cash.L.D q1854 3) => Cash.L.orClash _ _ _ _ q1858 (Cash.L.refute _ _ q823) (Cash.L.negD _ _ _ q1862 q1853)
                                                                   have q1865 := @Cash.L.unpackD ℝ q5 q1854 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1864)
                                                                   have q1866 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q5 q1114) rfl
                                                                   have q1867 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q5 q11) rfl
                                                                   have q1868 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q1677) rfl
                                                                   let q1869 := Cash.Proof.leaf ⟨0, 256, 0⟩ q11
                                                                   let q1870 := Cash.Proof.leaf ⟨256, 0, 0⟩ q1677
                                                                   have q1871 := Cash.Proof.mulL _ _ _ _ _ _ q1867 q1868 (@Cash.Proof.aj ℝ q5 q1869 q1870)
                                                                   let q1872 := Cash.Proof.leaf ⟨0, 256, 0⟩ q1114
                                                                   have q1873 := @Cash.Proof.aj ℝ q5 q1872 (Cash.Proof.node q1869 q1870)
                                                                   have q1874 := Cash.Proof.heqMul _ _ _ q1865 (Cash.Proof.mulL _ _ _ _ _ _ q1866 q1871 q1873)
                                                                   have q1875 := @Cash.Proof.aLeaf ℝ q5 q11 (⟨199999, 0, 0⟩) (⟨0, 256, 0⟩) (⟨199743, 0, 0⟩) rfl
                                                                   let q1876 := Cash.Proof.leaf ⟨199743, 0, 0⟩ q11
                                                                   have q1877 := Cash.Proof.right0 _ _ _ _ _ q1875 (@Cash.Proof.aj ℝ q5 q1876 q1870)
                                                                   let q1878 := Cash.Proof.node q1876 q1870
                                                                   let q1879 := Cash.Proof.leaf ⟨0, 199999, 0⟩ q1808
                                                                   have q1880 := Cash.Proof.left0 _ _ _ _ _ q1877 (@Cash.Proof.aj ℝ q5 q1878 q1879)
                                                                   have q1881 := @Cash.Proof.aj ℝ q5 q1872 (Cash.Proof.node q1878 q1879)
                                                                   have q1882 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q1852 q1874 (Cash.Proof.right1 _ _ _ _ _ q1880 q1881)
                                                                   have q1883 := @Cash.Proof.aLeaf ℝ q5 q11 (⟨0, 64, 0⟩) (⟨199743, 0, 0⟩) (⟨199679, 0, 0⟩) rfl
                                                                   let q1884 := Cash.Proof.leaf ⟨199679, 0, 0⟩ q11
                                                                   have q1885 := Cash.Proof.right0 _ _ _ _ _ q1883 (@Cash.Proof.aj ℝ q5 q1884 q1870)
                                                                   let q1886 := Cash.Proof.node q1884 q1870
                                                                   have q1887 := Cash.Proof.left1 _ _ _ _ _ q1885 (@Cash.Proof.aj ℝ q5 q1799 q1886)
                                                                   let q1888 := Cash.Proof.node q1799 q1886
                                                                   have q1889 := Cash.Proof.right0 _ _ _ _ _ q1887 (@Cash.Proof.aj ℝ q5 q1888 q1879)
                                                                   have q1890 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q1802 q1872) (Cash.Proof.node q1888 q1879)
                                                                   have q1891 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q1802 q1872) q1889 q1890
                                                                   have q1892 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q1804 q1882 q1891
                                                                   have q1893 := @Cash.Proof.aLeaf ℝ q5 q1690 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1894 := @Cash.Proof.cLeaf ℝ q5 q1690 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1895 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1690) q1596 (Cash.Proof.leaf ⟨2, 0, 0⟩ q1690) Cash.Proof.z q1596 q1894 (@Cash.Proof.azl ℝ q5 q1596)
                                                                   have q1896 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q343) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q341) q92 q1893 q1895
                                                                   have q1897 := Cash.Proof.both _ _ _ _ _ _ _ q1894 q1604 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1898 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q1690) rfl
                                                                   have q1899 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q1595) rfl
                                                                   have q1900 := Cash.Proof.mulL _ _ _ _ _ _ q1898 q1899 (@Cash.Proof.aj ℝ _ q1691 _)
                                                                   have q1901 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q1900 (Cash.L.negD _ _ 4 q1897 (Cash.L.packD _ _ q1896))
                                                                   have q1902 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q1691 (Cash.Proof.leaf ⟨0, 1, 1⟩ q1595)) Cash.Proof.Kind.eq q1901
                                                                   have q1903 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 15999920000, 0⟩) (⟨0, 15999920000, 0⟩) (@Cash.Proof.epsR ℝ q5 q1690) rfl
                                                                   have q1904 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 15999920000, 0⟩) (⟨7999960000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q1595) rfl
                                                                   have q1905 := Cash.Proof.mulL _ _ _ _ _ _ q1903 q1904 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q1906 := @Cash.Proof.aLeaf ℝ q5 q1266 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1907 := @Cash.Proof.cLeaf ℝ q5 q1266 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1908 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1657)
                                                                   have q1909 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q1262) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q1655) q1818 q1906
                                                                     (Cash.Proof.left0 _ _ _ _ _ q1907 q1908)
                                                                   have q1910 := @Cash.Proof.cLeaf ℝ q5 q1657 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q1911 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1266) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1657) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1266) (Cash.Proof.leaf
                                                                     ⟨0, 1, 0⟩ q1657) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1907 q1910 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1912 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q1266) rfl
                                                                   have q1913 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q1657) rfl
                                                                   let q1914 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1657
                                                                   have q1915 := Cash.Proof.mulL _ _ _ _ _ _ q1912 q1913 (@Cash.Proof.aj ℝ q5 q1267 q1914)
                                                                   have q1916 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q1915 (Cash.L.negD _ _ 4 q1911 (Cash.L.packD _ _ q1909))
                                                                   have q1917 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q1267 q1914) Cash.Proof.Kind.eq q1916
                                                                   have q1918 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1599992, 0⟩) (⟨0, 1599992, 0⟩) (@Cash.Proof.epsR ℝ q5 q1266) rfl
                                                                   have q1919 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1599992, 0⟩) (⟨799996, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q1657) rfl
                                                                   let q1920 := Cash.Proof.leaf ⟨0, 1599992, 0⟩ q1266
                                                                   let q1921 := Cash.Proof.leaf ⟨799996, 0, 0⟩ q1657
                                                                   have q1922 := Cash.Proof.mulL _ _ _ _ _ _ q1918 q1919 (@Cash.Proof.aj ℝ q5 q1920 q1921)
                                                                   have q1923 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q1902 q1905) (Cash.Proof.heqMul _ _ _ q1917 q1922) (@Cash.Proof.right1 ℝ _ q1920 q1921 _ _ _
                                                                     (@Cash.Proof.left1 ℝ _ _ _ q1921 _ _ (@Cash.Proof.aj ℝ _ _ q1921) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q1920 _))
                                                                   let q1924 := Cash.Proof.node q1872 q1920
                                                                   have q1925 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q1872 q1920) (@Cash.Proof.aj ℝ q5 q1802 q1924)
                                                                   let q1926 := Cash.Proof.node (Cash.Proof.leaf ⟨7999960000, 0, 0⟩ q1595) q1921
                                                                   let q1927 := Cash.Proof.node q1888 q1926
                                                                   have q1928 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q1888 q1926) (@Cash.Proof.aj ℝ q5 q1927 q1879)
                                                                   let q1929 := Cash.Proof.leaf ⟨0, 15999920000, 0⟩ q1690
                                                                   let q1930 := Cash.Proof.node q1927 q1879
                                                                   have q1931 := Cash.Proof.right1 _ _ _ _ _ q1928 (@Cash.Proof.aj ℝ q5 q1929 q1930)
                                                                   have q1932 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q1802 q1924) (Cash.Proof.node q1929 q1930)
                                                                   have q1933 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q1892 q1923 (Cash.Proof.both _ _ _ _ _ _ _ q1925 q1931 q1932)
                                                                   have q1934 := @Cash.Proof.cLeaf ℝ q5 q935 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q1935 := @Cash.Proof.both ℝ _ q951 q1219 q936 q1248 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1934 q1247 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1936 := @Cash.Proof.cLeaf ℝ q5 q935 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q1937 := @Cash.Proof.normNeg ℝ _ (Real.log q2) q936 q951 (@Cash.Proof.normAtom ℝ q5 (Real.log q2)) q1936
                                                                   have q1938 := @Cash.Proof.cLeaf ℝ q5 q1218 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q1939 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q1938
                                                                   have q1940 := Cash.Proof.normSub _ _ _ _ _ q1937 q1939 (@Cash.Proof.aj ℝ q5 q951 q1219)
                                                                   have q1941 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q1940 (And.right (And.right (Cash.L.Rules.inv q2)))
                                                                   have q1942 := @Cash.L.negD ℝ _ (Cash.Proof.node q951 q1219) (Cash.Proof.node q936 q1248) 4 q1935 (Cash.L.packD _ _ q1941)
                                                                   have q1943 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q936 q1248) Cash.Proof.Kind.eq q1942
                                                                   have q1944 := @Cash.Proof.aLeaf ℝ q5 q866 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1945 := @Cash.Proof.cLeaf ℝ q5 q866 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1946 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q866) q768 (Cash.Proof.leaf ⟨2, 0, 0⟩ q866) Cash.Proof.z q768 q1945 (@Cash.Proof.azl ℝ q5 q768)
                                                                   have q1947 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q865) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q765) q232 q1944 q1946
                                                                   have q1948 := @Cash.Proof.cLeaf ℝ q5 q766 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q1949 := Cash.Proof.both _ _ _ _ _ _ _ q1945 q1948 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1950 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q866) rfl
                                                                   have q1951 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q766) rfl
                                                                   have q1952 := Cash.Proof.mulL _ _ _ _ _ _ q1950 q1951 (@Cash.Proof.aj ℝ _ q869 _)
                                                                   have q1953 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q1952 (Cash.L.negD _ _ 4 q1949 (Cash.L.packD _ _ q1947))
                                                                   have q1954 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q869 (Cash.Proof.leaf ⟨0, 1, 1⟩ q766)) Cash.Proof.Kind.eq q1953
                                                                   have q1955 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048, 0⟩) (⟨0, 2048, 0⟩) (@Cash.Proof.epsR ℝ q5 q866) rfl
                                                                   have q1956 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2048, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q766) rfl
                                                                   have q1957 := Cash.Proof.mulL _ _ _ _ _ _ q1955 q1956 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q1958 := @Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                                                                   have q1959 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                                   have q1960 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                   have q1961 := Cash.L.log2Lower _ _ q45 (Cash.Proof.left0 _ _ _ _ _ q1959 q1960)
                                                                   have q1962 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q1963 := Cash.Proof.both _ _ _ _ _ _ _ q1959 q1962 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1964 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                   have q1965 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q50 rfl
                                                                   have q1966 := Cash.Proof.mulL _ _ _ _ _ _ q1964 q1965 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q1967 := Cash.L.posScaleD _ _ _ 2 q1958 q1966 (Cash.L.negD _ _ 1 q1963 (Cash.L.packD _ _ q1961))
                                                                   have q1968 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
                                                                     (⟨50000000, 0, 34657358⟩) rfl
                                                                   have q1969 := Cash.Proof.both _ _ _ _ _ _ _ q17 q1968 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1970 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                     (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q1969 q1967)
                                                                   have q1971 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨96090123561662364310699632879, 0, 49999999⟩) (⟨0, 96090123561662364310699632879, 49999999⟩)
                                                                     (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                   have q1972 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨96090123561662364310699632879, 0, 49999999⟩) (⟨2772574897056130685281, 0, 0⟩) q50 rfl
                                                                   have q1973 := Cash.Proof.mulL _ _ _ _ _ _ q1971 q1972 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q1974 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q1954 q1957) (Cash.Proof.hmul _ _ _ _ _ q1970 q55 q1973)
                                                                     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                                   have q1975 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q1943 q1974 (@Cash.Proof.both ℝ _ q936 q1248 _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ q936 _ _
                                                                     (@Cash.Proof.ajs ℝ _ q936 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q1248 _) (@Cash.Proof.aj ℝ _ _ _))
                                                                   have q1976 := @Cash.Proof.aLeaf ℝ q5 q1660 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1977 := @Cash.Proof.cLeaf ℝ q5 q1660 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1978 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1660) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1808) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1660) Cash.Proof.z (Cash.Proof.leaf
                                                                     ⟨1, 0, 0⟩ q1808) q1977 q1843
                                                                   have q1979 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q1656) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q1807) q1814 q1976 q1978
                                                                   have q1980 := @Cash.Proof.cLeaf ℝ q5 q1808 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q1981 := Cash.Proof.both _ _ _ _ _ _ _ q1977 q1980 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1982 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q1660) rfl
                                                                   have q1983 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q1808) rfl
                                                                   let q1984 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1808
                                                                   have q1985 := Cash.Proof.mulL _ _ _ _ _ _ q1982 q1983 (@Cash.Proof.aj ℝ q5 q1661 q1984)
                                                                   have q1986 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q1985 (Cash.L.negD _ _ 4 q1981 (Cash.L.packD _ _ q1979))
                                                                   have q1987 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q1661 q1984) Cash.Proof.Kind.eq q1986
                                                                   have q1988 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 399998, 0⟩) (⟨0, 399998, 0⟩) (@Cash.Proof.epsR ℝ q5 q1660) rfl
                                                                   have q1989 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 399998, 0⟩) (⟨199999, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q1808) rfl
                                                                   let q1990 := Cash.Proof.leaf ⟨0, 399998, 0⟩ q1660
                                                                   let q1991 := Cash.Proof.leaf ⟨199999, 0, 0⟩ q1808
                                                                   have q1992 := Cash.Proof.mulL _ _ _ _ _ _ q1988 q1989 (@Cash.Proof.aj ℝ q5 q1990 q1991)
                                                                   have q1993 := @Cash.Proof.aLeaf ℝ q5 q512 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1994 := @Cash.Proof.cLeaf ℝ q5 q512 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q1995 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q512) q744 (Cash.Proof.leaf ⟨2, 0, 0⟩ q512) Cash.Proof.z q744 q1994 (@Cash.Proof.azl ℝ q5 q744)
                                                                   have q1996 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q353) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q351) q80 q1993 q1995
                                                                   have q1997 := @Cash.Proof.cLeaf ℝ q5 q742 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q1998 := Cash.Proof.both _ _ _ _ _ _ _ q1994 q1997 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q1999 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q512) rfl
                                                                   have q2000 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q742) rfl
                                                                   let q2001 := Cash.Proof.leaf ⟨0, 1, 1⟩ q742
                                                                   have q2002 := Cash.Proof.mulL _ _ _ _ _ _ q1999 q2000 (@Cash.Proof.aj ℝ q5 q513 q2001)
                                                                   have q2003 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q2002 (Cash.L.negD _ _ 4 q1998 (Cash.L.packD _ _ q1996))
                                                                   have q2004 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q513 q2001) Cash.Proof.Kind.eq q2003
                                                                   have q2005 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 127999360000, 0⟩) (⟨0, 127999360000, 0⟩) (@Cash.Proof.epsR ℝ q5 q512) rfl
                                                                   have q2006 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 127999360000, 0⟩) (⟨63999680000, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q742) rfl
                                                                   let q2007 := Cash.Proof.leaf ⟨0, 127999360000, 0⟩ q512
                                                                   let q2008 := Cash.Proof.leaf ⟨63999680000, 0, 0⟩ q742
                                                                   have q2009 := Cash.Proof.mulL _ _ _ _ _ _ q2005 q2006 (@Cash.Proof.aj ℝ q5 q2007 q2008)
                                                                   have q2010 := @Cash.Proof.aLeaf ℝ q5 q63 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q2011 := @Cash.Proof.cLeaf ℝ q5 q63 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q2012 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q665)
                                                                   have q2013 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q62) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q333) q335 q2010
                                                                     (Cash.Proof.left0 _ _ _ _ _ q2011 q2012)
                                                                   have q2014 := @Cash.Proof.cLeaf ℝ q5 q665 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q2015 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q63) (Cash.Proof.leaf ⟨1, 0, 0⟩ q665) (Cash.Proof.leaf ⟨2, 0, 0⟩ q63) (Cash.Proof.leaf
                                                                     ⟨0, 1, 0⟩ q665) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2011 q2014 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q2016 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q63) rfl
                                                                   have q2017 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q665) rfl
                                                                   let q2018 := Cash.Proof.leaf ⟨0, 1, 1⟩ q665
                                                                   have q2019 := Cash.Proof.mulL _ _ _ _ _ _ q2016 q2017 (@Cash.Proof.aj ℝ q5 q64 q2018)
                                                                   have q2020 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q2019 (Cash.L.negD _ _ 4 q2015 (Cash.L.packD _ _ q2013))
                                                                   have q2021 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q64 q2018) Cash.Proof.Kind.eq q2020
                                                                   have q2022 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1638391808, 0⟩) (⟨0, 1638391808, 0⟩) (@Cash.Proof.epsR ℝ q5 q63) rfl
                                                                   have q2023 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1638391808, 0⟩) (⟨819195904, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q665) rfl
                                                                   let q2024 := Cash.Proof.leaf ⟨0, 1638391808, 0⟩ q63
                                                                   let q2025 := Cash.Proof.leaf ⟨819195904, 0, 0⟩ q665
                                                                   have q2026 := Cash.Proof.mulL _ _ _ _ _ _ q2022 q2023 (@Cash.Proof.aj ℝ q5 q2024 q2025)
                                                                   have q2027 := @Cash.Proof.aLeaf ℝ q5 q1560 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q2028 := @Cash.Proof.cLeaf ℝ q5 q1560 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   have q2029 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q624)
                                                                   have q2030 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q785) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q622) q253 q2027
                                                                     (Cash.Proof.left0 _ _ _ _ _ q2028 q2029)
                                                                   have q2031 := @Cash.Proof.cLeaf ℝ q5 q624 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q2032 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1560) (Cash.Proof.leaf ⟨1, 0, 0⟩ q624) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1560) (Cash.Proof.leaf
                                                                     ⟨0, 1, 0⟩ q624) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2028 q2031 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q2033 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q1560) rfl
                                                                   have q2034 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q624) rfl
                                                                   let q2035 := Cash.Proof.leaf ⟨0, 1, 1⟩ q624
                                                                   have q2036 := Cash.Proof.mulL _ _ _ _ _ _ q2033 q2034 (@Cash.Proof.aj ℝ q5 q1561 q2035)
                                                                   have q2037 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q2036 (Cash.L.negD _ _ 4 q2032 (Cash.L.packD _ _ q2030))
                                                                   have q2038 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q1561 q2035) Cash.Proof.Kind.eq q2037
                                                                   have q2039 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ q5 q1560) rfl
                                                                   have q2040 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q624) rfl
                                                                   let q2041 := Cash.Proof.leaf ⟨0, 32, 0⟩ q1560
                                                                   let q2042 := Cash.Proof.leaf ⟨16, 0, 0⟩ q624
                                                                   have q2043 := Cash.Proof.mulL _ _ _ _ _ _ q2039 q2040 (@Cash.Proof.aj ℝ q5 q2041 q2042)
                                                                   have q2044 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q2021 q2026) (Cash.Proof.heqMul _ _ _ q2038 q2043) (@Cash.Proof.left1 ℝ _ q2024 q2025 _ _ _
                                                                     (@Cash.Proof.right1 ℝ _ q2041 q2042 q2025 _ _ (@Cash.Proof.aj ℝ _ q2025 q2042) (@Cash.Proof.aj ℝ _ q2041 _)) (@Cash.Proof.aj ℝ _ q2024 _))
                                                                   have q2045 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q2004 q2009) q2044 (@Cash.Proof.both ℝ _ q2007 q2008 q2024 _ _ _ _
                                                                     (@Cash.Proof.ajs ℝ _ q2007 q2024) (@Cash.Proof.right1 ℝ _ q2041 _ q2008 _ _ (@Cash.Proof.aj ℝ _ q2008 _) (@Cash.Proof.aj ℝ _ q2041 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                   have q2046 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q1987 q1992) q2045 (@Cash.Proof.right1 ℝ _ _ _ _ _ _
                                                                     (@Cash.Proof.both ℝ _ q1990 q1991 q2041 _ _ _ _ (@Cash.Proof.ajs ℝ _ q1990 q2041) (@Cash.Proof.aj ℝ _ q1991 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                   have q2047 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 96090123561662364310699632879, 49999999⟩ Cash.Proof.eps) q2024
                                                                   let q2048 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 96090123561662364310699632879, 49999999⟩ Cash.Proof.eps) q2024
                                                                   have q2049 := Cash.Proof.right0 _ _ _ _ _ q2047 (@Cash.Proof.aj ℝ q5 q2048 q2007)
                                                                   let q2050 := Cash.Proof.node q2048 q2007
                                                                   let q2051 := Cash.Proof.leaf ⟨0, 2048, 0⟩ q866
                                                                   let q2052 := Cash.Proof.node q2051 q936
                                                                   have q2053 := Cash.Proof.left0 _ _ _ _ _ q2049 (@Cash.Proof.aj ℝ q5 q2050 q2052)
                                                                   let q2054 := Cash.Proof.leaf ⟨1024, 0, 0⟩ q766
                                                                   let q2055 := Cash.Proof.node q1248 (Cash.Proof.node q2054 (Cash.Proof.leaf ⟨2772574897056130685281, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                                   let q2056 := Cash.Proof.node q2008 (Cash.Proof.node q2025 q2042)
                                                                   let q2057 := Cash.Proof.node q1991 q2056
                                                                   let q2058 := Cash.Proof.node q2041 q1990
                                                                   let q2059 := Cash.Proof.node q2055 q2057
                                                                   have q2060 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q2055 q2057) (@Cash.Proof.aj ℝ q5 q2058 q2059)
                                                                   have q2061 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q2050 q2052) (Cash.Proof.node q2058 q2059)
                                                                   have q2062 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q1975 q2046 (Cash.Proof.both _ _ _ _ _ _ _ q2053 q2060 q2061)
                                                                   have q2063 := @Cash.Proof.cLeaf ℝ q5 q1808 (⟨0, 199999, 0⟩) (⟨199999, 0, 0⟩) rfl
                                                                   have q2064 := @Cash.Proof.right0 ℝ _ q1991 q2056 q1879 Cash.Proof.z q2056 q2063 (@Cash.Proof.azl ℝ q5 q2056)
                                                                   let q2065 := Cash.Proof.node q2055 q2056
                                                                   have q2066 := @Cash.Proof.right1 ℝ _ q2055 q2057 q1879 q2056 q2065 q2064 (@Cash.Proof.aj ℝ q5 q2055 q2056)
                                                                   have q2067 := Cash.Proof.left1 _ _ _ _ _ q2066 (@Cash.Proof.aj ℝ q5 q1927 q2065)
                                                                   let q2068 := Cash.Proof.node q1990 q1929
                                                                   have q2069 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q1929 q1990) (@Cash.Proof.aj ℝ q5 q2041 q2068)
                                                                   let q2070 := Cash.Proof.node q2041 q2068
                                                                   let q2071 := Cash.Proof.node q1927 q2065
                                                                   have q2072 := Cash.Proof.both _ _ _ _ _ _ _ q2069 q2067 (@Cash.Proof.aj ℝ q5 q2070 q2071)
                                                                   let q2073 := Cash.Proof.node q1802 q2007
                                                                   have q2074 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q1802 q2007) (@Cash.Proof.aj ℝ q5 q2048 q2073)
                                                                   let q2075 := Cash.Proof.node q2048 q2073
                                                                   let q2076 := Cash.Proof.node q2052 q1924
                                                                   have q2077 := Cash.Proof.both _ _ _ _ _ _ _ q2074 (@Cash.Proof.ajs ℝ q5 q1924 q2052) (@Cash.Proof.aj ℝ q5 q2075 q2076)
                                                                   have q2078 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q2075 q2076) (Cash.Proof.node q2070 q2071)
                                                                   have q2079 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q1933 q2062 (Cash.Proof.both _ _ _ _ _ _ _ q2077 q2072 q2078)
                                                                   have q2080 := @Cash.Proof.aLeaf ℝ q5 q63 (⟨0, 3199984, 0⟩) (⟨0, 1638391808, 0⟩) (⟨0, 1641591792, 0⟩) rfl
                                                                   let q2081 := Cash.Proof.leaf ⟨0, 1641591792, 0⟩ q63
                                                                   have q2082 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 96090123561662364310699632879, 49999999⟩ Cash.Proof.eps) q2081
                                                                   let q2083 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 96090123561662364310699632879, 49999999⟩ Cash.Proof.eps) q2081
                                                                   have q2084 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q2080 q2082) (@Cash.Proof.aj ℝ q5 q2083 q1591)
                                                                   let q2085 := Cash.Proof.node q2083 q1591
                                                                   have q2086 := Cash.Proof.left0 _ _ _ _ _ q2084 (@Cash.Proof.aj ℝ q5 q2085 q1642)
                                                                   let q2087 := Cash.Proof.node q1494 q2007
                                                                   have q2088 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q1494 q2007) (@Cash.Proof.aj ℝ q5 q2087 q1426)
                                                                   let q2089 := Cash.Proof.node q2087 q1426
                                                                   have q2090 := Cash.Proof.right1 _ _ _ _ _ q2088 (@Cash.Proof.aj ℝ q5 q1802 q2089)
                                                                   have q2091 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q2085 q1642) (Cash.Proof.node q1802 q2089)
                                                                   let q2092 := Cash.Proof.node q936 q1453
                                                                   have q2093 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q1453 q936) (@Cash.Proof.aj ℝ q5 q2051 q2092)
                                                                   let q2094 := Cash.Proof.node q2051 q2092
                                                                   have q2095 := Cash.Proof.left1 _ _ _ _ _ q2093 (@Cash.Proof.aj ℝ q5 q1761 q2094)
                                                                   have q2096 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q1761 q2094) q1924
                                                                   have q2097 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q2086 q2090 q2091) (Cash.Proof.right0 _ _ _ _ _ q2095 q2096) (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q2098 := @Cash.Proof.cLeaf ℝ q5 q1560 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                   have q2099 := @Cash.Proof.left1 ℝ _ q1773 q1566 q2041 Cash.Proof.z q1773 q2098 (@Cash.Proof.azr ℝ q5 q1773)
                                                                   have q2100 := @Cash.Proof.cLeaf ℝ q5 q1660 (⟨399998, 0, 0⟩) (⟨0, 399998, 0⟩) rfl
                                                                   have q2101 := @Cash.Proof.left1 ℝ _ q1645 q1666 q1990 Cash.Proof.z q1645 q2100 (@Cash.Proof.azr ℝ q5 q1645)
                                                                   have q2102 := @Cash.Proof.cLeaf ℝ q5 q1690 (⟨15999920000, 0, 0⟩) (⟨0, 15999920000, 0⟩) rfl
                                                                   have q2103 := @Cash.Proof.left1 ℝ _ q1684 (Cash.Proof.leaf ⟨15999920000, 0, 0⟩ q1690) q1929 Cash.Proof.z q1684 q2102 (@Cash.Proof.azr ℝ q5 q1684)
                                                                   have q2104 := Cash.Proof.left0 _ _ _ _ _ q2103 (@Cash.Proof.aj ℝ q5 q1684 q1717)
                                                                   let q2105 := Cash.Proof.node q1684 q1717
                                                                   have q2106 := Cash.Proof.both _ _ _ _ _ _ _ q2101 q2104 (@Cash.Proof.aj ℝ q5 q1645 q2105)
                                                                   let q2107 := Cash.Proof.node q1645 q2105
                                                                   have q2108 := Cash.Proof.both _ _ _ _ _ _ _ q2099 q2106 (@Cash.Proof.aj ℝ q5 q1773 q2107)
                                                                   have q2109 := @Cash.Proof.aj ℝ q5 q1522 (Cash.Proof.node q1773 q2107)
                                                                   have q2110 := @Cash.Proof.cLeaf ℝ q5 q1557 (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) rfl
                                                                   have q2111 := @Cash.Proof.cLeaf ℝ q5 q1677 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
                                                                   have q2112 := @Cash.Proof.right1 ℝ _ q1884 q1870 q1685 Cash.Proof.z q1884 q2111 (@Cash.Proof.azr ℝ q5 q1884)
                                                                   have q2113 := @Cash.Proof.both ℝ _ q1567 q1685 q1799 q1886 Cash.Proof.z q1884 q1884 q2110 q2112 (@Cash.Proof.azl ℝ q5 q1884)
                                                                   have q2114 := @Cash.Proof.cLeaf ℝ q5 q1595 (⟨0, 7999960000, 0⟩) (⟨7999960000, 0, 0⟩) rfl
                                                                   have q2115 := @Cash.Proof.cLeaf ℝ q5 q1657 (⟨0, 799996, 0⟩) (⟨799996, 0, 0⟩) rfl
                                                                   have q2116 := @Cash.Proof.both ℝ _ q1617 q1667 (Cash.Proof.leaf ⟨7999960000, 0, 0⟩ q1595) q1921 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2114 q2115
                                                                     (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q2117 := Cash.Proof.both _ _ _ _ _ _ _ q2113 q2116 (@Cash.Proof.azr ℝ q5 q1884)
                                                                   have q2118 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 39999800000000, 0⟩)
                                                                     (⟨2772574897056130685281, 0, 0⟩) (⟨2772574857056330685281, 0, 0⟩) rfl
                                                                   have q2119 := @Cash.Proof.aj ℝ q5 q2054 (Cash.Proof.leaf ⟨2772574857056330685281, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                   let q2120 := Cash.Proof.node q2054 (Cash.Proof.leaf ⟨2772574857056330685281, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                   have q2121 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q2118 q2119) (@Cash.Proof.aj ℝ q5 q1248 q2120)
                                                                   have q2122 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q1248 q2120) q2056
                                                                   have q2123 := Cash.Proof.both _ _ _ _ _ _ _ q2117 (Cash.Proof.right0 _ _ _ _ _ q2121 q2122) (@Cash.Proof.aj ℝ _ q1884 _)
                                                                   have q2124 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q2108 q2109) q2123 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q2125 := Cash.Proof.both _ _ _ _ _ _ _ q2097 q2124 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q2126 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q1781 q2079 q2125
                                                                   have q2127 := @Cash.Proof.cLeaf ℝ q5 q126 (⟨255998720000, 0, 0⟩) (⟨0, 255998720000, 0⟩) rfl
                                                                   have q2128 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨96090123561662364310699632879, 0, 49999999⟩) (⟨0, 96090123561662364310699632879, 49999999⟩) rfl
                                                                   have q2129 := @Cash.Proof.cLeaf ℝ q5 q63 (⟨1641591792, 0, 0⟩) (⟨0, 1641591792, 0⟩) rfl
                                                                   have q2130 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨96090123561662364310699632879, 0, 49999999⟩ Cash.Proof.eps) q1341 (Cash.Proof.leaf
                                                                     ⟨0, 96090123561662364310699632879, 49999999⟩ Cash.Proof.eps) q2081 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2128 q2129 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q2131 := Cash.Proof.both _ _ _ _ _ _ _ q2130 q2127 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q2132 := @Cash.Proof.cLeaf ℝ q5 q158 (⟨25599872, 0, 0⟩) (⟨0, 25599872, 0⟩) rfl
                                                                   have q2133 := @Cash.Proof.both ℝ _ (Cash.Proof.node q1343 q132) q164 q2085 q1642 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2131 q2132 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q2134 := @Cash.Proof.cLeaf ℝ q5 q192 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
                                                                   have q2135 := @Cash.Proof.cLeaf ℝ q5 q495 (⟨3199984, 0, 0⟩) (⟨0, 3199984, 0⟩) rfl
                                                                   have q2136 := @Cash.Proof.cLeaf ℝ q5 q512 (⟨127999360000, 0, 0⟩) (⟨0, 127999360000, 0⟩) rfl
                                                                   have q2137 := @Cash.Proof.both ℝ _ q501 q528 q1494 q2007 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2135 q2136 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q2138 := @Cash.Proof.cLeaf ℝ q5 q583 (⟨31999840000, 0, 0⟩) (⟨0, 31999840000, 0⟩) rfl
                                                                   have q2139 := @Cash.Proof.both ℝ _ q716 q589 q2087 q1426 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2137 q2138 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q2140 := @Cash.Proof.both ℝ _ q198 q1349 q1802 q2089 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2134 q2139 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q2141 := Cash.Proof.both _ _ _ _ _ _ _ q2133 q2140 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q2142 := @Cash.Proof.cLeaf ℝ q5 q763 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
                                                                   have q2143 := @Cash.Proof.cLeaf ℝ q5 q854 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                   have q2144 := @Cash.Proof.both ℝ _ q838 q860 q1513 q1716 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2142 q2143 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q2145 := @Cash.Proof.cLeaf ℝ q5 q866 (⟨2048, 0, 0⟩) (⟨0, 2048, 0⟩) rfl
                                                                   have q2146 := @Cash.Proof.cLeaf ℝ q5 q957 (⟨65536, 0, 0⟩) (⟨0, 65536, 0⟩) rfl
                                                                   have q2147 := Cash.Proof.both _ _ _ _ _ _ _ q1934 q2146 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q2148 := @Cash.Proof.both ℝ _ q892 q1000 q2051 q2092 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2145 q2147 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q2149 := @Cash.Proof.both ℝ _ q1361 q1311 q1761 q2094 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2144 q2148 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q2150 := @Cash.Proof.cLeaf ℝ q5 q1114 (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
                                                                   have q2151 := @Cash.Proof.cLeaf ℝ q5 q1266 (⟨1599992, 0, 0⟩) (⟨0, 1599992, 0⟩) rfl
                                                                   have q2152 := @Cash.Proof.left1 ℝ _ q9 q1272 q1920 Cash.Proof.z q9 q2151 (@Cash.Proof.azr ℝ q5 q9)
                                                                   have q2153 := @Cash.Proof.both ℝ _ q1120 (Cash.Proof.node q9 q1272) q1872 q1920 Cash.Proof.z q9 q9 q2150 q2152 (@Cash.Proof.azl ℝ q5 q9)
                                                                   have q2154 := Cash.Proof.both _ _ _ _ _ _ _ q2149 q2153 (@Cash.Proof.azl ℝ q5 q9)
                                                                   have q2155 := Cash.Proof.both _ _ _ _ _ _ _ q2141 q2154 (@Cash.Proof.azl ℝ q5 q9)
                                                                   have q2156 := @Cash.Proof.cLeaf ℝ q5 q1263 (⟨0, 3199984, 0⟩) (⟨3199984, 0, 0⟩) rfl
                                                                   have q2157 := @Cash.Proof.cLeaf ℝ q5 q1111 (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) rfl
                                                                   have q2158 := @Cash.Proof.both ℝ _ q1273 q1121 q1496 q1514 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2156 q2157 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q2159 := @Cash.Proof.cLeaf ℝ q5 q123 (⟨0, 703996480000, 0⟩) (⟨703996480000, 0, 0⟩) rfl
                                                                   have q2160 := @Cash.Proof.cLeaf ℝ q5 q912 (⟨0, 16384, 0⟩) (⟨16384, 0, 0⟩) rfl
                                                                   have q2161 := @Cash.Proof.both ℝ _ q1375 q922 q1771 q1554 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2159 q2160 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q2162 := @Cash.Proof.cLeaf ℝ q5 q1085 (⟨0, 255998720000, 0⟩) (⟨255998720000, 0, 0⟩) rfl
                                                                   have q2163 := @Cash.Proof.cLeaf ℝ q5 q137 (⟨0, 7999960000, 0⟩) (⟨7999960000, 0, 0⟩) rfl
                                                                   have q2164 := @Cash.Proof.both ℝ _ q1093 q146 q1589 q1615 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2162 q2163 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q2165 := @Cash.Proof.cLeaf ℝ q5 q640 (⟨0, 12799936, 0⟩) (⟨12799936, 0, 0⟩) rfl
                                                                   have q2166 := @Cash.Proof.both ℝ _ q1377 q648 q1622 q1643 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2164 q2165 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q2167 := @Cash.Proof.cLeaf ℝ q5 q189 (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) rfl
                                                                   have q2168 := @Cash.Proof.cLeaf ℝ q5 q208 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                   have q2169 := @Cash.Proof.both ℝ _ q199 (Cash.Proof.leaf ⟨2, 0, 0⟩ q208) q1684 q1717 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2167 q2168 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q2170 := Cash.Proof.both _ _ _ _ _ _ _ q2166 q2169 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q2171 := @Cash.Proof.both ℝ _ q1381 q1382 q1773 q2107 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2161 q2170 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q2172 := @Cash.Proof.both ℝ _ q1303 (Cash.Proof.node q1381 q1382) q1522 (Cash.Proof.node q1773 q2107) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2158 q2171
                                                                     (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q2173 := @Cash.Proof.aLeaf ℝ q5 q11 (⟨0, 199680, 0⟩) (⟨199679, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q2174 := @Cash.Proof.cLeaf ℝ q5 q766 (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) rfl
                                                                   have q2175 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2772574857056330685281, 0⟩)
                                                                     (⟨2772574857056330685281, 0, 0⟩) rfl
                                                                   have q2176 := Cash.Proof.both _ _ _ _ _ _ _ q2174 q2175 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q2177 := Cash.Proof.both _ _ _ _ _ _ _ q1247 q2176 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q2178 := @Cash.Proof.cLeaf ℝ q5 q742 (⟨0, 63999680000, 0⟩) (⟨63999680000, 0, 0⟩) rfl
                                                                   have q2179 := @Cash.Proof.cLeaf ℝ q5 q665 (⟨0, 819195904, 0⟩) (⟨819195904, 0, 0⟩) rfl
                                                                   have q2180 := @Cash.Proof.cLeaf ℝ q5 q624 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                                                                   have q2181 := @Cash.Proof.both ℝ _ q675 q634 q2025 q2042 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2179 q2180 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q2182 := @Cash.Proof.both ℝ _ q758 q680 q2008 (Cash.Proof.node q2025 q2042) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2178 q2181 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q2183 := Cash.Proof.both _ _ _ _ _ _ _ q2177 q2182 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q2184 := Cash.Proof.both _ _ _ _ _ _ _ q2173 q2183 (@Cash.Proof.azr ℝ q5 q12)
                                                                   have q2185 := Cash.Proof.both _ _ _ _ _ _ _ q2172 q2184 (@Cash.Proof.azl ℝ q5 q12)
                                                                   have q2186 := Cash.Proof.both _ _ _ _ _ _ _ q2155 q2185 (@Cash.Proof.aj ℝ q5 q9 q12)
                                                                   have q2188 := Cash.Proof.both _ _ _ _ _ _ _ q34 q880 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                   have q2190 := fun (q1 : (¬(Stage.e p).s ^ 2 ≤ q3 :)) => have q1243 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q1242 (Cash.Proof.negLE _ _ _ q1) :); have q1251 := (fun
                                                                     (q1217 : Cash.L.D q1220 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q1144) q1244 q1246 q1249 _ _ 1 _ (@Cash.L.topD ℝ q5 q1144)
                                                                     (Cash.L.refute _ _ q1237) (Cash.L.packD _ _ q1243) q1217 (@Eq.refl Bool true) :); have q1252 := (@Cash.L.unpackD ℝ q5 q1220 Cash.Proof.Kind.gt
                                                                     (Cash.L.refute _ _ q1251) :); have q1258 := (Cash.Proof.hadd _ _ _ _ _ q1216 q1252 (Cash.Proof.right0 _ _ _ _ _ q1256 q1257) :);
                                                                     have q1284 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q1258 q1275 q1283 :); have q1306 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q1193 q1284
                                                                     (Cash.Proof.both _ _ _ _ _ _ _ q1302 q1304 q1305) :); have q1339 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q1110 q1306 q1338 :);
                                                                     have q1395 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q739 q1339 q1394 :);
                                                                     have q2187 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q1395 q2126 q2186 :);
                                                                     have q2189 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q43 q2187 q2188 :); (Cash.Proof.hfalse q2189 :)
                                                                   exact Classical.byContradiction q2190)

/-- Input claim (supplied by `SAM.sampling`). -/
def NeedsSampling : Prop :=
  ∀ {G : Scale} {kx : Sig G} {C : HX G kx} (c : SAM.Clock G) (V : C.Obj),
    SAM.Sampling c V

private theorem finish (sam : NeedsSampling) (p : (fixed Stage)) (l : Live p) :
    Can (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).L) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℝ) (by
            (set_option backward.isDefEq.respectTransparency false in
             have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
               (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.L) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
             exact Transfer.doneClose _ _ q8))) (model p) := by
  refine ⟨host p, by (suffices q0 : ∀ (p : Stage), Fits (Stage.e p) (Stage.stock p) from (by
                         set_option backward.isDefEq.respectTransparency false in
                         have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                           (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (model._proof_1 p) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e
                           (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (host._proof_1 p) _ q4 :); have q8 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d)
                           (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p))) (Transfer.Prog.push PUnit.{1} (fun ρ => Env)
                           (fixed Env) Transfer.Prog.empty (model p)) (host p) (fun i => ⟨PUnit.unit, Stage.e (q2 i)⟩) (fun i => Stage.stock (q2 i)) q6 q7 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => Fits ρ.1.2 ρ.2) _ _ q8 :);
                           have q11 := (Transfer.finish _ _ q9 (fun (q10 : ShelfModel.Sample) => q0 (q2 q10)) :); (Transfer.doneBase q1 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q12 :)
                         exact Transfer.doneClose _ _ q14); clear p l; intro p); exact p.fits, ?_⟩
  intro G kx C h V d odd u active
  let a : Console p V := {
    hostAction := u
    live := fun g ready => active _ (by (suffices q0 : ∀ (p : Stage) (g : Gates p), Ready (Stage.e p) (Stage.stock p) p.L⁻¹ g → Ready (Stage.e p) (Stage.stock p) p.L⁻¹ g from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                                            let q10 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7) q7 g
                                            let q18 := Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty (model p)
                                            let q19 := Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q18
                                            have q28 := fun (q21 : ShelfModel.Stage) => have q26 := (fun (q22 : ShelfModel.Sample → Stage) (q23 : Rep q21 p q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                              (fixed Stage) _ p _ q22 (@Transfer.Prog.models_empty q21) q23 :); have q25 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.L) _ (fixed ℝ) _ q24 (@Transfer.tr_std q21 Type ℝ) :);
                                              (Transfer.doneBase q21 _ q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 Type Stage) q26 :)
                                            have q30 := Transfer.doneClose _ _ q28
                                            let q46 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Env) × Stock ρ.2.d) (fun ρ => Stock.Table ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q19 q18 (host p))
                                            have q52 := fun (q32 : ShelfModel.Stage) => have q50 := (fun (q33 : ShelfModel.Sample → Stage) (q34 : Rep q32 p q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                              (fixed Stage) _ p _ q33 (@Transfer.Prog.models_empty q32) q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q35 :); have q49 := (fun (q37 : Reidx q32)
                                              (q38 : (i : ShelfModel.Sample) → Gates (q33 (q37.run i))) (q39 : Rep q37.stage g q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q33 (q37.run i))
                                              (@Transfer.Prog.models_empty q37.stage) (Rep.reidx q34 q37) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (model._proof_1 p) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Env)
                                              (fixed Env) _ (model p) _ (fun i => Stage.e (q33 (q37.run i))) (@Transfer.Prog.models_empty q37.stage) q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (host._proof_1 p) _ q40 :);
                                              have q44 := (@Transfer.Prog.models_push q37.stage ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q19 q18 (host p) (fun i => ⟨PUnit.unit, Stage.e (q33 (q37.run i))⟩) (fun i => Stage.stock (q33
                                              (q37.run i))) q42 q43 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Stock.Table ρ.2) _ _ q44 :); have q47 := (@Transfer.Prog.models_push q37.stage ((_ : PUnit.{1}) × Stage) (fun ρ =>
                                              Gates ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7) q7 g (fun i => ⟨PUnit.unit, q33 (q37.run i)⟩) q38 q40 q39 :); have q48 := (@Transfer.Prog.fits q37.stage
                                              ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q10 q46 (fun i => ⟨⟨PUnit.unit, q33 (q37.run i)⟩, q38 i⟩) q47 q45 :); (Transfer.doneBase q37.stage _ q48 :) :);
                                              (Transfer.discharge _ _ _ _ _ q36 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 Type Stage) q50 :)
                                            have q54 := Transfer.doneClose _ _ q52
                                            have q66 := fun (q1 : ShelfModel.Stage) => have q64 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q61 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Gates (q2
                                              (q4.run i))) (q6 : Rep q4.stage g q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                              (Rep.reidx q3 q4) :); have q9 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ =>
                                              Gates ρ.2) q7) q7 g (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) q5 q8 q6 :); have q11 := (@Transfer.Prog.tr_readProp q4.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Ready
                                              (Stage.e ρ.1.2) (Stage.stock ρ.1.2) ρ.1.2.L⁻¹ ρ.2) q10 (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q9 :); have q60 := (fun (q12 : Reidx q4.stage) (q13 : ∀ (i : ShelfModel.Sample), Ready
                                              (Stage.e (q2 (q4.run (q12.run i)))) (Stage.stock (q2 (q4.run (q12.run i)))) (q2 (q4.run (q12.run i))).L⁻¹ (q5 (q12.run i))) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                              (fixed Stage) _ p _ (fun i => q2 (q4.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q4) q12) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
                                              (model._proof_1 p) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Env) (fixed Env) _ (model p) _ (fun i => Stage.e (q2 (q4.run (q12.run i))))
                                              (@Transfer.Prog.models_empty q12.stage) q15 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (host._proof_1 p) _ q14 :); have q20 := (@Transfer.Prog.models_push q12.stage
                                              ((_ : PUnit.{1}) × Env) (fun ρ => Stock ρ.2.d) q19 q18 (host p) (fun i => ⟨PUnit.unit, Stage.e (q2 (q4.run (q12.run i)))⟩) (fun i => Stage.stock (q2 (q4.run (q12.run i)))) q16 q17 :);
                                              have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q14 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Transfer.Prog.read
                                              ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => ρ.2.L) q7 (fixed ℝ) q30) _ (fun i => (q2 (q4.run (q12.run i))).L) q20 q29 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _
                                              (Transfer.doneClose _ _ q52) _ (@Transfer.Prog.models_push _ _ _ _ q7 g _ _ q14 (@Rep.reidx _ _ _ g q5 q6 q12)) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Stock.Table ρ.1.2) q46 _
                                              (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) (fun ρ => ρ.2) q10 q46 q54) _ (fun i => q5 (q12.run i)) q31 q53 :);
                                              have q56 := (Transfer.Prog.tr_readProp _ (fun ρ => Ready ρ.1.1.1.2 ρ.1.1.2 ρ.1.2⁻¹ ρ.2) _ _ q55 :); have q58 := (fun (q57 : ShelfModel.Sample) => q0 _ _ (q13 q57) :);
                                              (Transfer.doneBase q12.stage _ (Transfer.finish _ _ q56 q58) :) :); (Transfer.dischargeProof _ _ _ ready _ q11 q60 :) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                              (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q62 :); (Transfer.discharge _ _ _ _ _ q63 q61 :) :);
                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q64 :)
                                            exact Transfer.doneClose _ _ q66); clear p l u active g ready; intro p g ready); exact ready)
    length := d
    odd := odd }
  let := l.track h
  have : (meter p G).Fast := inferInstanceAs ((clock h).Fast)
  exact a.block (sam _ _)

/-- A stock with veto (per `Goal`), given Sampling. -/
theorem relative (sam : NeedsSampling) : Goal := by
  intro L h
  obtain ⟨p,l,eL,ee⟩ := realize h
  rw [← ee,← eL]
  exact finish sam p l

end OAI.NumberTheory.EllipticRank.Geo
