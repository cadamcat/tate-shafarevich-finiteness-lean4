-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Feed
public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Readout
public import OAI.NumberTheory.EllipticRank.FQ.Bounded

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Run
variable (z : Run) {R T : z.Reg}

def heard (x : z.Pool R) (f : z.Via R T) : ℝˢ := Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Shape (Production.frame (delta% (delta% ρ.1).2)).g) × Bundle
  (Production.frame (delta% (delta% (delta% ρ.1).1).2)).C (delta% (delta% ρ.1).2)) × Shape.Hom (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (fun ρ => ℝ) (fun ρ => Production.heardEnt
  (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Shape (Production.frame
  (delta% (delta% ρ.1).2)).g) × Bundle (Production.frame (delta% (delta% (delta% ρ.1).1).2)).C (delta% (delta% ρ.1).2)) (fun ρ => Shape.Hom (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (Input.Map (feed z) R T)
  (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Shape (Production.frame (delta% (delta% ρ.1).2)).g) (fun ρ => Bundle (Production.frame (delta% (delta% (delta% ρ.1).1).2)).C
  (delta% (delta% ρ.1).2)) (Pool z R) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) (fun ρ => Shape (Production.frame (delta% (delta% ρ.1).2)).g) (Input.shapes (feed z))
  (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame (delta% ρ.2)).g) (Input.shapes (feed z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty
  (delta% z.toPlayhouse.1)) (delta% R.1)) (delta% T.1)) x) f) (fixed ℝ) (by
                                                     (set_option backward.isDefEq.respectTransparency false in
                                                      have q4 := frameOf._proof_1 ((Playhouse.showing z.toPlayhouse z.v).p)
                                                      let q11 := Input.shapes (feed z)
                                                      have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q5 := (Transfer.Prog.rep_read _ _ _ _ _ q4 _
                                                        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _
                                                        (fun i => Production.frame (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q6 :); have q44 := (fun (q8 : Reidx q1)
                                                        (q9 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q8.run i))).g) (q10 : Rep q8.stage R.val q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _
                                                        ((feed z).f) _ (fun i => Production.frame (q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q4 _ (@Transfer.Prog.models_push _
                                                        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ _ q2 q3 q8))) :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        Shape ρ.2.g) q11 _ R.val _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q13 :); have q43 := (fun (q15 : Reidx q8.stage)
                                                        (q16 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2 (q8.run (q15.run i)))).C (q9 (q15.run i))) (q17 : Rep q15.stage x q16) =>
                                                        have q18 := (Transfer.Prog.rep_read _ _ _ _ _ q4 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx _ _ _ _ _
                                                        (@Rep.reidx q1 _ _ _ q2 q3 q8) q15)) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q8.run (q15.run i))))
                                                        (@Transfer.Prog.models_empty q15.stage) q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q19 :); have q42 := (fun (q21 : Reidx q15.stage)
                                                        (q22 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q8.run (q15.run (q21.run i))))).g) (q23 : Rep q21.stage T.val q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        Production) (fixed Production) _ ((Playhouse.showing z.toPlayhouse z.v).p) _ (fun i => q2 (q8.run (q15.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx
                                                        (Rep.reidx q3 q8) q15) q21) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q8.run (q15.run (q21.run i)))))
                                                        (@Transfer.Prog.models_empty q21.stage) (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q24) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ R.val _ (fun i => q9
                                                        (q15.run (q21.run i))) q25 (@Rep.reidx _ q11 _ R.val _ (@Rep.reidx _ q11 _ R.val q9 q10 q15) q21) :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        Shape ρ.1.2.g) q11 _ T.val _ q22 q26 q23 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q27 :); have q40 := (fun (q29 : Reidx q21.stage)
                                                        (q30 : (i : ShelfModel.Sample) → Shape.Hom (q9 (q15.run (q21.run (q29.run i)))) (q22 (q29.run i))) (q31 : Rep q29.stage f q30) => have q32 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                        (Rep.reidx q3 q8) q15) q21) q29 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q8.run (q15.run (q21.run (q29.run i)))))
                                                        (@Transfer.Prog.models_empty q29.stage) q32 :); have q34 := (Rep.reidx (@Rep.reidx _ q11 _ R.val _ (@Rep.reidx _ q11 _ R.val q9 q10 q15) q21) q29 :);
                                                        have q35 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q11 _ R.val _ (fun i => q9 (q15.run (q21.run (q29.run i)))) q33 q34 :);
                                                        have q36 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.2).g) q11 _ T.val _ (fun i => q22 (q29.run i)) q35 (@Rep.reidx _ q11 _ T.val q22 q23 q29) :);
                                                        have q37 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z R) _ x _ (fun i => q16 (q21.run (q29.run i))) q36 (@Rep.reidx _ _ _ x _
                                                        (@Rep.reidx _ _ _ x q16 q17 q21) q29) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (Input.Map (feed z) R T) _ f _ q30 q37 q31 :);
                                                        have q39 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Production.heardEnt ρ.1.1.1.1.2 ρ.1.2 ρ.2) _ (fixed ℝ) _ q38 (@Transfer.tr_std q29.stage Type ℝ) :);
                                                        (Transfer.doneBase q29.stage _ q39 :) :); (Transfer.discharge _ _ (Input.Map (feed z) R T) _ _ q28 q40 :) :); (Transfer.discharge _ _ q11 _ _ q20 q42 :) :); (Transfer.discharge _ _
                                                        (Pool z R) _ _ q14 q43 :) :); (Transfer.discharge _ _ q11 _ _ q7 q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q45 :)
                                                      exact Transfer.doneClose _ _ q47))

variable {x : z.Pool R}

lemma Feed.plain {z : Run} {R : z.Reg} {x : z.Pool R} (h : z.Feed x) :
    (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Bundle (Production.frame (delta% (delta% ρ.1).2)).C (delta% ρ.2)) (fun ρ => Production.Plain
       (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) (fun ρ => Bundle (Production.frame (delta% (delta% ρ.1).2)).C (delta% ρ.2))
      (Pool z R) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame (delta% ρ.2)).g) (Input.shapes (feed z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty
      (delta% z.toPlayhouse.1)) (delta% R.1)) x)) := by
  have s : z.feed.countOre x ≤ z.feed.M ^ 5 := by (set_option backward.isDefEq.respectTransparency false in
                                                   let q2 := Input.M (feed z) ^ 5
                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                   let q5 := Input.Gbig (feed z)
                                                   let q6 := Tropic.Step.one q4
                                                   have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (feed z).G) q5 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Input.g_size _)))
                                                   have q10 := fun (q8 : Tropic.Good q4 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
                                                   let q11 : (Tropic.Basis q4) := { base := 35, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Input.M (feed z))) (Tropic.fork q4 4
                                                     (Tropic.fork q4 3 (fun h => q2) fun h => Input.countOre (feed z) x) (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 q5 (Input.M (feed z))) fun h => Tropic.Op.sub q4 (Input.countOre
                                                     (feed z) x) q2)) }
                                                   have q12 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q11 0 q6 35 rfl rfl)
                                                   have q13 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v (feed z).G) _ q12) 4
                                                   have q14 := Tropic.spot_intro q4 q11 2 (Input.M (feed z)) 35 rfl rfl
                                                   have q16 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q5 (Input.M (feed z)))) (Tropic.Op.leSub q4 q5 (Input.M (feed z))) (@And.right _ _ (@And.right _ _ (@Input.g_size _)))
                                                   have q17 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro q4 q11 5 _ 35 rfl rfl) q16
                                                   have q22 := fun (q20 : Tropic.Good q4 true true q5) => have q21 := (Tropic.Step.sign_zero q4 q5 (@And.left _ _ (@Input.g_size _)) q20 :); (Tropic.Step.cmp_z _ _ _ _ q7 q21 :)
                                                   have q24 := fun (q15 : ¬Tropic.Promo q4 true q5 (Input.M (feed z))) => have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))
                                                     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q14 q15) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))) q17 :); have q19 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q11 _ q5 _
                                                     (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 5 _ 35 rfl rfl) _ _ q14 q5 _ (Tropic.spot_intro q4 q11 1 q5 35 rfl rfl) (@Tropic.Op.subRow q4 q5 _))) _ q18 :);
                                                     (Tropic.Lin.finish q4 q11 true q5 true (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.spot_intro q4 q11 1 q5 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                        (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))) q19 0 (@Tropic.checked q4 q11 _ 35 rfl rfl) q22 :)
                                                   have q25 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q24)
                                                   let q26 := Tropic.Step.two q4
                                                   have q27 := Tropic.Step.cmp_link _ q26 _ _ q25 (Tropic.Step.cmp_z _ _ _ _ q7)
                                                   have q28 := Tropic.Mag.ofPow _ _ _ _ q14 _ _ (Tropic.spot_intro q4 q11 3 q2 35 rfl rfl) _ rfl q27
                                                   have q29 := Tropic.Mag.ofUnit _ _ (Scale.v (feed z).G) _ (Tropic.Mag.negUnit _ _ _ q28)
                                                   have q30 := Tropic.spot_intro q4 q11 4 (Input.countOre (feed z) x) 35 rfl rfl
                                                   have q32 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 6 _ 35 rfl rfl) q2 _
                                                     (Tropic.spot_intro q4 q11 3 q2 35 rfl rfl) _ _ q30 (@Tropic.Op.subRow q4 _ q2)))
                                                   have q40 := fun (q38 : Tropic.Good q4 true true q2) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q24) (@Iff.mp _ _ (@Tropic.Step.pow_odd q4 _ q2 2 rfl _) q38)
                                                   have q46 := fun (q44 : Tropic.Good q4 false false q2) => Tropic.Step.cmp_link _ q26 _ _ q25 (Tropic.Step.cmp_z _ _ _ _ q7) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q2 4 rfl) q44)
                                                   have q52 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 4) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 2)) 5)
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))))) (Tropic.Pack.plus
                                                     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) 5) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 35 3)))))))) 35 rfl rfl
                                                   have q54 := fun (q1 : ¬Input.countOre (feed z) x ≤ q2) => have q35 := (fun (q33 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (Input.countOre (feed z) x) q2)) => q1 (@Iff.mpr _ _
                                                     (@Tropic.Op.leSub q4 _ q2) (@Tropic.Step.sign_cover q4 _ q33)) :); have q36 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (@Tropic.spot_intro q4 q11 6 _ 35 rfl rfl)
                                                     (Classical.byContradiction q35) :); have q42 := (fun (q31 : ¬Tropic.Promo q4 true q2 (Input.countOre (feed z) x)) => have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q30 q31) (Tropic.Pack.spot (Nat.pow 35 6)) q36 :); (Tropic.Lin.finish q4 q11 true q2 true (Tropic.Pack.spot
                                                     (Nat.pow 35 3)) (Tropic.spot_intro q4 q11 3 q2 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot
                                                     (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.spot (Nat.pow 35 6))))
                                                     (Tropic.Lin.plus _ _ _ _ _ q32 _ q37) 0 (@Tropic.checked q4 q11 _ 35 rfl rfl) q40 :) :); have q43 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q42) :);
                                                     have q47 := (Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ (Tropic.spot_intro q4 q11 0 q6 35 rfl rfl) (fine h) (Tropic.Step.cmp_link _ q26 _ _ q43 q46) (Tropic.Mag.rootMark q4 (Scale.v
                                                     (feed z).G)) :); have q48 := (Tropic.Mag.plus _ _ _ _ q13 _ (Tropic.Mag.plus _ _ _ _ q29 _ q47) :); have q49 := (Tropic.Mag.weak _ _ _ q26 _ _
                                                     (Tropic.spot_intro q4 q11 3 q2 35 rfl rfl) _ _ q30 q43 q46 (Tropic.Mag.twoMark q4 (Scale.v (feed z).G)) :); have q50 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q11 _ _
                                                     (@Tropic.Mag.weak q4 q11 _ q26 q5 _ (Tropic.spot_intro q4 q11 1 q5 35 rfl rfl) _ _ q14 q25 (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.twoMark q4 _)) 5) _ q49 :);
                                                     have q51 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q11 _ _ (@Tropic.Mag.strong q4 q11 _ _ q6 _ (Tropic.spot_intro q4 q11 0 q6 35 rfl rfl) q5 _
                                                     (Tropic.spot_intro q4 q11 1 q5 35 rfl rfl) q7 q10) 4) _ q50 :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q6 35 rfl rfl) _ _
                                                     (Tropic.spot_intro q4 q11 1 q5 35 rfl rfl) q7 q10 _ (Tropic.Mag.plus _ _ _ _ q48 _ q51) q52 :); (Tropic.Mag.finish _ _ q53 :)
                                                   exact Classical.byContradiction q54)
  have q := h.cue
  (suffices qqq0 : ∀ (P : Production) (capture : Shape (Production.frame P).g) {x : Bundle (Production.frame P).C capture}, Production.Cue P x → Nat.cast (SlotList.size x.l) ≤ HPow.hPow (α := ℝ) (Nat.cast (Production.frame P).s.M)
     (OfNat.ofNat (nat_lit 5)) → Production.Plain P x from (by
      set_option backward.isDefEq.respectTransparency false in
      have qq6 := frameOf._proof_1 ((Playhouse.showing z.toPlayhouse z.v).p)
      let qq13 := Input.shapes (feed z)
      have qq33 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 5 (Input.M (feed z))
      have qq57 := fun (qq1 : ShelfModel.Stage) => have qq55 := (fun (qq2 : ShelfModel.Sample → Production) (qq3 : Rep qq1 z.p qq2) => have qq53 := (fun (qq4 : Reidx qq1) (qq5 : ∀ (i : ShelfModel.Sample), qq2 (qq4.run i) = qq2
        (qq4.run i)) => have qq7 := (Transfer.Prog.rep_read _ _ _ _ _ qq6 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq4.stage) (@Rep.reidx qq1 _ _ _ qq2 qq3 qq4)) :);
        have qq8 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (qq2 (qq4.run i))) (@Transfer.Prog.models_empty qq4.stage) qq7 :); have qq9 := (Transfer.Prog.rep_readType _
        (fun ρ => Shape ρ.2.g) _ _ qq8 :); have qq52 := (fun (qq10 : Reidx qq4.stage) (qq11 : (i : ShelfModel.Sample) → Shape (Production.frame (qq2 (qq4.run (qq10.run i)))).g) (qq12 : Rep qq10.stage R.val qq11) =>
        have qq14 := (Transfer.Prog.rep_read _ _ _ _ _ qq6 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq10.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx qq1 _ _ _ qq2 qq3 qq4) qq10)) :);
        have qq15 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (qq2 (qq4.run (qq10.run i)))) (@Transfer.Prog.models_empty qq10.stage) qq14 :);
        have qq16 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) qq13 _ R.val _ qq11 qq15 qq12 :); have qq17 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ qq16 :); have qq51 := (fun (qq18 : Reidx qq10.stage)
        (qq19 : (i : ShelfModel.Sample) → Bundle (Production.frame (qq2 (qq4.run (qq10.run (qq18.run i))))).C (qq11 (qq18.run i))) (qq20 : Rep qq18.stage x qq19) => have qq21 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq4) qq10) qq18 :);
        have qq22 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => qq2 (qq4.run (qq10.run (qq18.run i)))) (@Transfer.Prog.models_empty qq18.stage) qq21 :); have qq23 := (Transfer.Prog.models_push _
        (fun ρ => Shape (Production.frame ρ.2).g) qq13 _ R.val _ (fun i => qq11 (qq18.run i)) qq22 (@Rep.reidx _ qq13 _ R.val qq11 qq12 qq18) :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2)
        (Pool z R) _ x _ qq19 qq23 qq20 :); have qq25 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Cue ρ.1.1.2 ρ.2) _ _ qq24 :); have qq50 := (fun (qq26 : Reidx qq18.stage) (qq27 : ∀ (i : ShelfModel.Sample), Production.Cue (qq2
        (qq4.run (qq10.run (qq18.run (qq26.run i))))) (qq19 (qq26.run i))) => have qq28 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (qq2 (qq4.run (qq10.run (qq18.run
        (qq26.run i)))))) (@Transfer.Prog.models_empty qq26.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ qq6 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq26.stage)
        (@Rep.reidx _ _ _ _ _ qq21 qq26))) :); have qq29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) qq13 _ R.val _ (fun i => qq11 (qq18.run (qq26.run i))) qq28 (@Rep.reidx _ qq13 _ R.val _
        (@Rep.reidx _ qq13 _ R.val qq11 qq12 qq18) qq26) :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore (feed z) R) _ x _ (fun i => qq19 (qq26.run i)) qq29 (@Rep.reidx _ _ _ x qq19 qq20 qq26) :);
        have qq31 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.countOre._proof_1 (feed z) R x) _ qq30 :); have qq32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.countOre (feed z) x) _ (fun i => Nat.cast (SlotList.size
        (qq19 (qq26.run i)).l)) (@Transfer.Prog.models_empty qq26.stage) qq31 :); have qq34 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.M._proof_1 (feed z)) _ qq28 :); have qq35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (Input.M (feed z)) _ (fun i => Nat.cast (Production.frame (qq2 (qq4.run (qq10.run (qq18.run (qq26.run i)))))).s.M) (@Transfer.Prog.models_empty qq26.stage) qq34 :); have qq36 := (Transfer.Prog.rep_read _ _ _ _ _ qq33 _ qq35 :);
        have qq37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.M (feed z) ^ 5 :) _ ((fun i => Nat.cast (Production.frame (qq2 (qq4.run (qq10.run (qq18.run
        (qq26.run i)))))).s.M ^ 5 : (ShelfModel.Sample → ℝ)) :) qq32 qq36 :); have qq38 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq37 :); have qq49 := (fun (qq39 : Reidx qq26.stage)
        (qq40 : ∀ (i : ShelfModel.Sample), Nat.cast (SlotList.size (W := Catalog.Key (g := (Production.frame (qq2 (qq4.run (qq10.run (qq18.run (qq26.run (qq39.run i))))))).g) (Production.frame (qq2 (qq4.run (qq10.run (qq18.run (qq26.run
        (qq39.run i))))))).C) (Bundle.l (qq19 (qq26.run (qq39.run i))))) ≤ HPow.hPow (α := ℝ) (Nat.cast (Production.frame (qq2 (qq4.run (qq10.run (qq18.run (qq26.run (qq39.run i))))))).s.M) (OfNat.ofNat (nat_lit 5))) =>
        have qq41 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => qq2 (qq4.run (qq10.run (qq18.run (qq26.run (qq39.run i)))))) (@Transfer.Prog.models_empty qq39.stage) (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ qq21 qq26) qq39) :); have qq42 := (Rep.reidx (@Rep.reidx _ qq13 _ R.val _ (@Rep.reidx _ qq13 _ R.val qq11 qq12 qq18) qq26) qq39 :); have qq43 := (Transfer.Prog.models_push _ (fun ρ => Shape
        (Production.frame ρ.2).g) qq13 _ R.val _ (fun i => qq11 (qq18.run (qq26.run (qq39.run i)))) qq41 qq42 :); have qq44 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z R) _ x _ (fun i => qq19
        (qq26.run (qq39.run i))) qq43 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x qq19 qq20 qq26) qq39) :); have qq45 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Plain ρ.1.1.2 ρ.2) _ _ qq44 :); have qq47 := (fun
        (qq46 : ShelfModel.Sample) => qqq0 _ _ (qq27 (qq39.run qq46)) (qq40 qq46) :); (Transfer.doneBase qq39.stage _ (Transfer.finish _ _ qq45 qq47) :) :); (Transfer.dischargeProof _ _ _ s _ qq38 qq49 :) :);
        (Transfer.dischargeProof _ _ _ q _ qq25 qq50 :) :); (Transfer.discharge _ _ (Pool z R) _ _ qq17 qq51 :) :); (Transfer.discharge _ _ qq13 _ _ qq9 qq52 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ qq3 qq3) qq53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Production) qq55 :)
      exact Transfer.doneClose _ _ qq57); clear x h s q; intro P capture x q s); exact ⟨q,by exact_mod_cast s⟩

lemma listen (ω : Oracle.Eye) {F : Oracle.Read} {v} (b : Oracle.Bounded F)
    (e : ∀ w, z.feed.Good w → F w = v) :
    ω.eval F =ₐ[z.G.v] v := by
  obtain ⟨w,d,l⟩ := z.feed.optimistic ω b
  obtain ⟨w',d',l'⟩ := z.feed.pessimistic ω b
  rw [e w d] at l
  rw [e w' d'] at l'
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := ω.eval F
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := max (v - q2) 0
   let q7 := Tropic.Op.sub q5 q6 (v - q2)
   let q8 := q2 - v
   let q9 := Tropic.Step.zero q5
   let q10 : (Tropic.Basis q5) := { base := 21, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => max q8 0) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q8) (Tropic.fork q5 3 (fun h => q7) fun h => v)))
                                      (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q2) (Tropic.fork q5 6 (fun h => Tropic.Op.sub q5 (max q8 0) q8) fun h => v - q2)) (Tropic.fork q5 8 (fun h => q6) (Tropic.fork q5 9 (fun h =>
     Tropic.Op.sub q5 q6 q9) fun h => q9))) }
   have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q10 2 q8 21 rfl rfl) _ _ (Tropic.spot_intro q5 q10 4 v 21 rfl rfl) _ _ (Tropic.spot_intro q5 q10 5 q2 21 rfl rfl) (Tropic.Op.subRow q5 q2 v)
   have q12 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 6 _ 21 rfl rfl) q8 _ (Tropic.spot_intro q5 q10 2 q8 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 0 _ 21 rfl rfl) (@Tropic.Op.subRow q5 _ q8))
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q10 7 (v - q2) 21 rfl rfl) _ _ (Tropic.spot_intro q5 q10 5 q2 21 rfl rfl) _ _ (Tropic.spot_intro q5 q10 4 v 21 rfl rfl) (Tropic.Op.subRow q5 v q2)
   have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q10 _ (@Tropic.Lin.radd q5 q10 q7 _ (@Tropic.spot_intro q5 q10 3 q7 21 rfl rfl) _ _ (Tropic.spot_intro q5 q10 7 (v - q2) 21 rfl rfl) q6 _
     (@Tropic.spot_intro q5 q10 8 q6 21 rfl rfl) (@Tropic.Op.subRow q5 q6 _))) _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 9 _ 21 rfl rfl) q9 _ (@Tropic.spot_intro q5 q10 10 q9 21 rfl rfl) q6 _
     (@Tropic.spot_intro q5 q10 8 q6 21 rfl rfl) (@Tropic.Op.subRow q5 q6 q9))
   have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12) _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
   have q16 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q9)
   have q17 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q5 q10 10 q9 21 rfl rfl) q16
   have q18 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q15) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) q17
   let q21 := Tropic.Step.two q5
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q10 _ q11) _ (@Tropic.Lin.rzPlus q5 q10 _ (@Tropic.Lin.rzNeg q5 q10 _ q13) _ (@Tropic.Lin.radd q5 q10 q7 _ (@Tropic.spot_intro q5 q10 3 q7 21 rfl rfl) _ _
     (Tropic.spot_intro q5 q10 7 (v - q2) 21 rfl rfl) q6 _ (@Tropic.spot_intro q5 q10 8 q6 21 rfl rfl) (@Tropic.Op.subRow q5 q6 _)))
   have q24 := Tropic.spot_intro q5 q10 1 (Tropic.Step.one q5) 21 rfl rfl
   have q27 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (G z)) (Tropic.Step.one q5) q6) (@Iff.refl _) l'
   have q40 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q5 q10 6 _ 21 rfl rfl) (Tropic.Op.maxX q5 q8 q9)
   have q52 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (G z)) (Tropic.Step.one q5) (max q8 0)) (@Iff.refl _) l
   have q53 := Tropic.checked q5 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))))) 21 rfl rfl
   have q55 := fun (q1 : ¬AlmostEq (Scale.v (G z)) q2 v) => have q26 := (fun (q25 : ¬Tropic.Cmp q5 (Scale.v (G z)) (Tropic.Step.one q5) q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :); have q28 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q26) (Tropic.Step.cmp_z _ _ _ _ q27) :); have q30 := (fun (q23 : Tropic.Cmp q5 q21 q8 q6) => have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q10 8 q6 21 rfl rfl) _ _ q24 (@Iff.mp _ _
     (@Iff.refl _) l') (Tropic.Step.cmp_link _ _ _ _ q23 q28) _ (@Tropic.Mag.plus q5 q10 _ _ (@Tropic.Mag.weak q5 q10 _ _ _ _ q24 q8 _ (Tropic.spot_intro q5 q10 2 q8 21 rfl rfl) (Classical.byContradiction q26)
     (Tropic.Step.cmp_z _ _ _ _ q27) (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 q10 _ q21 q8 _ (Tropic.spot_intro q5 q10 2 q8 21 rfl rfl) q6 _ (Tropic.spot_intro q5 q10 8 q6 21 rfl rfl) q23 q28 (@Tropic.Mag.twoMark q5 _)))
     (@Tropic.checked q5 q10 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q29 :) :); have q31 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q10 8 q6 21 rfl rfl) q30 :); have q36 := (fun (q20 : ¬Tropic.Cmp q5 q21 q8 q7) =>
     have q32 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q10 3 q7 21 rfl rfl) q20 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 8)) q31 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 3))) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q8 _ q22) _ q33 :); (Tropic.Lin.finish q5 q10 false q8 true (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q5 q10 2 q8 21 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))) q34 0
     (@Tropic.checked q5 q10 _ 21 rfl rfl) q28 :) :); have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q28 :); have q38 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 q6 q9) true (Tropic.Op.maxComp q5
     (v - q2) q9 q37) :); have q39 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q5 q10 9 _ 21 rfl rfl) q38 :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 6)) q40 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 9))) q39 :); have q46 := (fun (q43 : Tropic.Good q5 true true q7) => have q44 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxX q5 (v - q2) q9) q43 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q36) q28 q44 :) :); have q48 := (fun (q3 : ¬Tropic.Promo q5 true q7 (max q8 0)) => have q19 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q10 0 (max q8 0) 21 rfl rfl) q3 :);
     have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q19 _ q41 :); (Tropic.Lin.finish q5 q10 true q7 true (Tropic.Pack.spot (Nat.pow 21 3)) (@Tropic.spot_intro q5 _ 3 q7 21 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3))
     (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 8))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 9)))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q42) 0 (@Tropic.checked q5 q10 _ 21 rfl rfl) q46 :) :); have q49 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48) :);
     have q50 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q5 q10 2 q8 21 rfl rfl) (Classical.byContradiction q26) (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.rootMark q5 (Scale.v (G z))) :);
     have q51 := (Tropic.Mag.plus _ _ _ _ q50 _ (@Tropic.Mag.plus q5 q10 _ _ (@Tropic.Mag.weak q5 q10 _ q21 q8 _ (Tropic.spot_intro q5 q10 2 q8 21 rfl rfl) q7 _ (Tropic.spot_intro q5 q10 3 q7 21 rfl rfl) (Classical.byContradiction q36) q28
     (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q10 _ q21 q7 _ (Tropic.spot_intro q5 q10 3 q7 21 rfl rfl) _ _ (Tropic.spot_intro q5 q10 0 (max q8 0) 21 rfl rfl) q49 q37 (@Tropic.Mag.twoMark q5 _))) :);
     have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q10 0 (max q8 0) 21 rfl rfl) _ _ q24 q52 (Tropic.Step.cmp_link _ q21 _ _ q49 q37) _ q51 q53 :); (Tropic.Mag.finish _ _ q54 :)
   exact Classical.byContradiction q55)

set_option maxHeartbeats 4000000 in
/-- Wiring read on a feed: image dimension matches physical entropy
(after normalization, in residue), since Gate's plain commitment
forces the oracle value. -/
lemma size_image (h : z.Feed x) (f : z.Via R T) :
    ((z.rc x).image f).dim.val =ₐ[z.G.v] z.heard x f := by
  refine (z.press.fee_ingot h.fine f).symm.trans ?_
  refine z.listen _ (z.feed.feeMap_bounded x f) ?_
  have b := h.plain
  (suffices q0 : ∀ (P : Production) (capture : Shape (Production.frame P).g) {x : Bundle (Production.frame P).C capture}, Production.Plain P x → ∀ (capture_1 : Shape (Production.frame P).g) (f : Shape.Hom capture capture_1)
     (w : Oracle.World), Frame.Good (Production.frame P) w → Frame.feeMap (Production.frame P) x f w = Production.heardEnt P x f from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := (Playhouse.showing z.toPlayhouse z.v).p
      let q9 := fixed Frame
      let q15 := Input.shapes (feed z)
      let q41 := Input.Map (feed z) R T
      let q52 := Playhouse.input z.toPlayhouse z.v
      let q53 := Input.feeMap q52 x f
      have q111 := fun (q67 : ShelfModel.Stage) => have q109 := (fun (q68 : ShelfModel.Sample → Production) (q69 : Rep q67 z.p q68) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q6 _ q68
        (@Transfer.Prog.models_empty q67) q69 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q6) _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame
        (q68 i)) (@Transfer.Prog.models_empty q67) q71 :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q72 :); have q108 := (fun (q74 : Reidx q67) (q75 : (i : ShelfModel.Sample) → Shape (Production.frame (q68
        (q74.run i))).g) (q76 : Rep q74.stage R.val q75) => have q77 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame (q68 (q74.run i))) (@Transfer.Prog.models_empty q74.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q9 (frameOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q6 _ _ (@Transfer.Prog.models_empty q74.stage) (@Rep.reidx q67 _ _ _ q68 q69 q74))) :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q15 _ R.val _ q75 q77 q76 :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q78 :); have q107 := (fun (q80 : Reidx q74.stage)
        (q81 : (i : ShelfModel.Sample) → Bundle (Production.frame (q68 (q74.run (q80.run i)))).C (q75 (q80.run i))) (q82 : Rep q80.stage x q81) => have q83 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q6 _
        (fun i => q68 (q74.run (q80.run i))) (@Transfer.Prog.models_empty q80.stage) (Rep.reidx (Rep.reidx q69 q74) q80) :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q6) _ q83 :);
        have q85 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame (q68 (q74.run (q80.run i)))) (@Transfer.Prog.models_empty q80.stage) q84 :); have q86 := (Transfer.Prog.rep_readType _
        (fun ρ => Shape ρ.2.g) _ _ q85 :); have q106 := (fun (q87 : Reidx q80.stage) (q88 : (i : ShelfModel.Sample) → Shape (Production.frame (q68 (q74.run (q80.run (q87.run i))))).g) (q89 : Rep q87.stage T.val q88) =>
        have q90 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame (q68 (q74.run (q80.run (q87.run i))))) (@Transfer.Prog.models_empty q87.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q9
        (frameOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q6 _ _ (@Transfer.Prog.models_empty q87.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q69 q74) q80) q87))) :); have q91 := (Transfer.Prog.models_push _
        (fun ρ => Shape ρ.2.g) q15 _ R.val _ (fun i => q75 (q80.run (q87.run i))) q90 (@Rep.reidx _ q15 _ R.val _ (@Rep.reidx _ q15 _ R.val q75 q76 q80) q87) :); have q92 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.2.g) q15 _ T.val _ q88 q91 q89 :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q92 :); have q97 := (Rep.reidx (Rep.reidx (Rep.reidx q69 q74) q80) q87 :); have q105 := (fun
        (q94 : Reidx q87.stage) (q95 : (i : ShelfModel.Sample) → Shape.Hom (q75 (q80.run (q87.run (q94.run i)))) (q88 (q94.run i))) (q96 : Rep q94.stage f q95) => have q98 := (Transfer.Prog.models_push _ (fun ρ => Production)
        (fixed Production) _ z.p _ (fun i => q68 (q74.run (q80.run (q87.run (q94.run i))))) (@Transfer.Prog.models_empty q94.stage) (Rep.reidx q97 q94) :); have q99 := (Rep.reidx (@Rep.reidx _ q15 _ R.val _
        (@Rep.reidx _ q15 _ R.val q75 q76 q80) q87) q94 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q15 _ R.val _ (fun i => q75 (q80.run (q87.run (q94.run i)))) q98 q99 :);
        have q101 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.2).g) q15 _ T.val _ (fun i => q88 (q94.run i)) q100 (@Rep.reidx _ q15 _ T.val q88 q89 q94) :); have q102 := (Transfer.Prog.models_push _ (fun ρ =>
        Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z R) _ x _ (fun i => q81 (q87.run (q94.run i))) q101 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q81 q82 q87) q94) :); have q103 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape.Hom ρ.1.1.2 ρ.1.2) q41 _ f _ q95 q102 q96 :); have q104 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Production.heardEnt ρ.1.1.1.1.2 ρ.1.2 ρ.2) _ (fixed ℝ) _ q103 (@Transfer.tr_std q94.stage Type ℝ) :);
        (Transfer.doneBase q94.stage _ q104 :) :); (Transfer.discharge _ _ q41 _ _ q93 q105 :) :); (Transfer.discharge _ _ q15 _ _ q86 q106 :) :); (Transfer.discharge _ _ (Pool z R) _ _ q79 q107 :) :);
        (Transfer.discharge _ _ q15 _ _ q73 q108 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67 (Type 2) Production) q109 :)
      have q136 := fun (q1 : ShelfModel.Stage) => have q134 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q132 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q6 _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
        (frameOf._proof_1 q6) _ q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q8 :);
        have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q10 :); have q131 := (fun (q12 : Reidx q4.stage) (q13 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q4.run (q12.run i)))).g)
        (q14 : Rep q12.stage R.val q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q9 (frameOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q6 _ _ (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q4) q12))) :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q15 _ R.val _ q13 q16 q14 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q17 :); have q130 := (fun (q19 : Reidx q12.stage)
        (q20 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2 (q4.run (q12.run (q19.run i))))).C (q13 (q19.run i))) (q21 : Rep q19.stage x q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Production)
        (fixed Production) _ z.p _ (fun i => q2 (q4.run (q12.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Shape
        (Production.frame ρ.2).g) q15 _ R.val _ (fun i => q13 (q19.run i)) q22 (@Rep.reidx _ q15 _ R.val q13 q14 q19) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2)
        (Pool z R) _ x _ q20 q23 q21 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Plain ρ.1.1.2 ρ.2) _ _ q24 :); have q129 := (fun (q26 : Reidx q19.stage) (q27 : ∀ (i : ShelfModel.Sample), Production.Plain (q2 (q4.run
        (q12.run (q19.run (q26.run i))))) (q20 (q26.run i))) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run (q12.run (q19.run (q26.run i))))))
        (@Transfer.Prog.models_empty q26.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q9 (frameOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q6 _ _ (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q4) q12) q19) q26))) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q28 :); have q128 := (fun (q30 : Reidx q26.stage) (q31 : (i : ShelfModel.Sample) → Shape (Production.frame (q2
        (q4.run (q12.run (q19.run (q26.run (q30.run i))))))).g) (q32 : Rep q30.stage T.val q31) => have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q6 _ _
        (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q19) q26) q30)) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _
        (fun i => Production.frame (q2 (q4.run (q12.run (q19.run (q26.run (q30.run i))))))) (@Transfer.Prog.models_empty q30.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q15 _ R.val _ (fun i => q13 (q19.run
        (q26.run (q30.run i)))) q34 (@Rep.reidx _ q15 _ R.val _ (@Rep.reidx _ q15 _ R.val _ (@Rep.reidx _ q15 _ R.val q13 q14 q19) q26) q30) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q15 _ T.val _ q31 q35 q32 :);
        have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q36 :); have q127 := (fun (q38 : Reidx q30.stage) (q39 : (i : ShelfModel.Sample) → Shape.Hom (q13 (q19.run (q26.run (q30.run (q38.run i))))) (q31
        (q38.run i))) (q40 : Rep q38.stage f q39) => have q54 := (Rep.reidx (@Rep.reidx _ q15 _ R.val _ (@Rep.reidx _ q15 _ R.val _ (@Rep.reidx _ q15 _ R.val q13 q14 q19) q26) q30) q38 :); have q121 := (fun (q42 : NSA.Obj.El Oracle.Worlds)
        (q43 : Reidx q38.stage) (q44 : ShelfModel.Sample → Oracle.World) (q45 : Rep q43.stage q42 q44) => have q46 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q12) q19) q26) q30) q38) q43 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q6 _ (fun i => q2 (q4.run (q12.run (q19.run (q26.run (q30.run (q38.run (q43.run i))))))))
        (@Transfer.Prog.models_empty q43.stage) q46 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q6) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame
        (q2 (q4.run (q12.run (q19.run (q26.run (q30.run (q38.run (q43.run i))))))))) (@Transfer.Prog.models_empty q43.stage) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ q42 _ q44 q49 q45 :);
        have q51 := (Transfer.Prog.tr_readProp _ (fun ρ => Frame.Good ρ.1.2 ρ.2) _ _ q50 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ q52.f _ (fun i => Production.frame (q2 (q4.run (q12.run (q19.run (q26.run (q30.run
        (q38.run (q43.run i))))))))) (@Transfer.Prog.models_empty q43.stage) q48 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes q52) _ R.val _ (fun i => q13 (q19.run (q26.run (q30.run (q38.run
        (q43.run i)))))) q55 (Rep.reidx q54 q43) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (Input.shapes q52) _ T.val _ (fun i => q31 (q38.run (q43.run i))) q56 (@Rep.reidx _ q15 _ T.val _
        (@Rep.reidx _ q15 _ T.val q31 q32 q38) q43) :); have q58 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q20 q21 q26) q30) q38) q43 :); have q59 := (Transfer.Prog.models_push _ (fun ρ =>
        Bundle ρ.1.1.2.C ρ.1.2) (Input.Ore q52 R) _ x _ (fun i => q20 (q26.run (q30.run (q38.run (q43.run i))))) q57 q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (Input.Map q52 R T) _ f _ (fun i => q39
        (q43.run i)) q59 (@Rep.reidx _ q41 _ f q39 q40 q43) :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.feeMap._proof_1 q52 R T x f) _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q43.stage) (@Transfer.tr_std q43.stage Type Oracle.World) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q62 (@Transfer.tr_std q43.stage Type ℝ) :); have q64 := (@Transfer.Prog.models_push q43.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds
        (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (fixed ℝ)) q53 (fun i =>
        ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i => Frame.feeMap (Production.frame (q2 (q4.run (q12.run (q19.run (q26.run (q30.run (q38.run (q43.run i))))))))) (q20 (q26.run (q30.run (q38.run (q43.run i))))) (q39 (q43.run i))) q63 q61 :);
        have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q42 _ q44 q64 q45 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds (fixed ℝ) q53 q42) _ q65 :);
        have q112 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q12.run (q19.run (q26.run (q30.run (q38.run (q43.run i)))))))) (@Transfer.Prog.models_empty q43.stage) q46 :);
        have q113 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q15 _ R.val _ (fun i => q13 (q19.run (q26.run (q30.run (q38.run (q43.run i)))))) q112 (Rep.reidx q54 q43) :); have q114 := (Rep.reidx
        (@Rep.reidx _ q15 _ T.val q31 q32 q38) q43 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.2).g) q15 _ T.val _ (fun i => q31 (q38.run (q43.run i))) q113 q114 :);
        have q116 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z R) _ x _ (fun i => q20 (q26.run (q30.run (q38.run (q43.run i))))) q115 q58 :); have q117 := (Transfer.Prog.models_push _
        (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q41 _ f _ (fun i => q39 (q43.run i)) q116 (@Rep.reidx _ q41 _ f q39 q40 q43) :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q111) _ q117 :);
        have q119 := (Transfer.tr_eq _ _ (ieval q53 q42) (heard z x f) _ _ q66 q118 :); (Transfer.tr_arrow (Input.Good (feed z) q42) _ _ _ q51 q119 :) :); have q122 := (Transfer.tr_all _ _ (fun w => Input.Good
        (feed z) w → ieval q53 w = heard z x f) (fun i w => Frame.Good (Production.frame (q2 (q4.run (q12.run (q19.run (q26.run (q30.run (q38.run i)))))))) w → Frame.feeMap (Production.frame (q2 (q4.run (q12.run (q19.run (q26.run (q30.run
        (q38.run i)))))))) (q20 (q26.run (q30.run (q38.run i)))) (q39 i) w = Production.heardEnt (q2 (q4.run (q12.run (q19.run (q26.run (q30.run (q38.run i))))))) (q20 (q26.run (q30.run (q38.run i)))) (q39 i))
        (@Transfer.tr_std q38.stage Type Oracle.World) q121 :); have q125 := (fun (q123 : ShelfModel.Sample) => q0 _ _ (q27 (q30.run (q38.run q123))) (q31 (q38.run q123)) (q39 q123) :); (Transfer.doneBase q38.stage _
        (Transfer.finish _ _ q122 q125) :) :); (Transfer.discharge _ _ q41 _ _ q37 q127 :) :); (Transfer.discharge _ _ q15 _ _ q29 q128 :) :); (Transfer.dischargeProof _ _ _ b _ q25 q129 :) :); (Transfer.discharge _ _
        (Pool z R) _ _ q18 q130 :) :); (Transfer.discharge _ _ q15 _ _ q11 q131 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q132 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q134 :)
      exact Transfer.doneClose _ _ q136); clear x size_image h f b; intro P capture x b capture f)
  intro w hw; exact P.cold_heard b hw f

end Run

end OAI.NumberTheory.EllipticRank.Casting
