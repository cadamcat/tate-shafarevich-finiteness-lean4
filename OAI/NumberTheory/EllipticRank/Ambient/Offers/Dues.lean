-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Aisle
public import OAI.NumberTheory.EllipticRank.Ambient.Supply.Supply

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] snapshot

namespace Advert
variable {z : Playhouse} (f : Advert z)

def entry : ℝˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) (fun ρ => ℝ) (fun ρ => Flyer.entry (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer
  (delta% ρ.2).toScenery) (Playhouse.Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) f) (fixed ℝ) (by
                      (set_option backward.isDefEq.respectTransparency false in
                       have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Flyer (q2
                         (q4.run i)).toScenery) (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                         (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Flyer.entry ρ.2) _
                         (fixed ℝ) _ q8 (@Transfer.tr_std q4.stage Type ℝ) :); (Transfer.doneBase q4.stage _ q9 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                         (PUnit.{1}) _ _ _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3)) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q12 :)
                       exact Transfer.doneClose _ _ q14))
def due (t : ℝˢ) : ℝˢ := Transfer.Prog.read ((_ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) × ℝ) (fun ρ => ℝ) (fun ρ => Flyer.due (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer (delta% ρ.2).toScenery) (Playhouse.Adverts z)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) f) t) (fixed ℝ) (by
                             (set_option backward.isDefEq.respectTransparency false in
                              have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q15 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Flyer (q2
                                (q4.run i)).toScenery) (q6 : Rep q4.stage f q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ q5 q9 q6 :); have q13 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q4.stage t q7) =>
                                have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ t _ q7 q10 q8 :); have q12 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Flyer.due ρ.1.2 ρ.2) _ (fixed ℝ) _ q11
                                (@Transfer.tr_std q4.stage Type ℝ) :); (Transfer.doneBase q4.stage _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q13 :) :); (Transfer.discharge _ _
                                (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3)) q15 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q17 :)
                              exact Transfer.doneClose _ _ q19))
def factor : ℝˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) (fun ρ => ℝ) (fun ρ => Sharp.discFactor (Stamp.m (delta% ρ.2).s (Scenery.n (delta% (delta% ρ.1).2).toScenery))) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Production) (fun ρ => Flyer (delta% ρ.2).toScenery) (Playhouse.Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) f) (fixed ℝ) (by
                       (set_option backward.isDefEq.respectTransparency false in
                        have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Flyer (q2
                          (q4.run i)).toScenery) (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                          (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Sharp.discFactor
                          (Stamp.m ρ.2.s (Scenery.n ρ.1.2.toScenery))) _ (fixed ℝ) _ q8 (@Transfer.tr_std q4.stage Type ℝ) :); (Transfer.doneBase q4.stage _ q9 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _
                          (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3)) q10 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q12 :)
                        exact Transfer.doneClose _ _ q14))

/-- Height budget with width allowance `t`, without rebate. -/
def fare (t : ℝˢ) :=
  t*f.s.nu + z.coeff*f.s.self + f.s.t*f.s.nu*(f.factor*(z.k.rd/2))

lemma mult : 1 ≤ f.factor ∧ f.factor ≤ 4 := by
  (suffices q0 : ∀ (P : Production) (f : Flyer P.toScenery), OfNat.ofNat (nat_lit 1) ≤ Sharp.discFactor (Stamp.m f.s (Scenery.n P.toScenery)) ∧ Sharp.discFactor (Stamp.m f.s (Scenery.n P.toScenery)) ≤ Nat.cast (nat_lit 4) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q23 := fun (q10 : ShelfModel.Stage) => have q21 := (fun (q11 : ShelfModel.Sample → Production) (q12 : Rep q10 z.p q11) => have q19 := (fun (q13 : Reidx q10) (q14 : (i : ShelfModel.Sample) → Flyer (q11 (q13.run i)).toScenery)
        (q15 : Rep q13.stage f q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q11 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q12 q13) :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ q14 q16 q15 :); have q18 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Sharp.discFactor (Stamp.m ρ.2.s
        (Scenery.n ρ.1.2.toScenery))) _ (fixed ℝ) _ q17 (@Transfer.tr_std q13.stage Type ℝ) :); (Transfer.doneBase q13.stage _ q18 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType q10 _ _ _ _
        (@Transfer.Prog.models_push q10 (PUnit.{1}) _ _ _ z.p _ q11 (@Transfer.Prog.models_empty q10) q12)) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type 2) Production) q21 :)
      have q29 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
      have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q38 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q36 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Flyer (q2 (q4.run (q6.run i))).toScenery) (q8 : Rep q6.stage f q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1)
        (@Transfer.Prog.models_empty q6.stage) (@Transfer.tr_std q6.stage ℝ 1) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q6.run i)))
        (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ q7 q24 q8 :);
        have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q23) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (factor f) _ (fun i => Sharp.discFactor (Stamp.m (q7 i).s (Scenery.n (q2 (q4.run
        (q6.run i))).toScenery))) q9 q26 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (factor f) _ (fun i => Sharp.discFactor (Stamp.m
        (q7 i).s (Scenery.n (q2 (q4.run (q6.run i))).toScenery))) (@Transfer.Prog.models_empty q6.stage) q26 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 4 _ (fun i => Nat.cast 4) q30 (@Transfer.tr_std q6.stage ℝ
        (Nat.cast 4)) :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q31 :); have q34 := (fun (q33 : ShelfModel.Sample) => q0 (q2 (q4.run (q6.run q33))) (q7 q33) :); have q35 := (Transfer.finish _ _
        (Transfer.tr_and _ _ _ _ q28 q32) q34 :); (Transfer.doneBase q6.stage _ q35 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.p q2 q3 q4))) q36 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q38 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q40 :)
      exact Transfer.doneClose _ _ q42); clear f mult; intro P f); unfold Sharp.discFactor; split <;> norm_num

lemma exact_factor (h : z.high.Dyad f.s) : f.factor = 1 := by
  (suffices q0 : ∀ (P : Production) (f : Flyer P.toScenery), (∃ (k : ℕ), Stamp.m f.s P.dial.n = Nat.cast (nat_lit 2) ^ k) → Sharp.discFactor (Stamp.m f.s (Scenery.n P.toScenery)) = OfNat.ofNat (nat_lit 1) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q13 := (Playhouse.high z).n
      have q43 := fun (q30 : ShelfModel.Stage) => have q41 := (fun (q31 : ShelfModel.Sample → Production) (q32 : Rep q30 z.p q31) => have q39 := (fun (q33 : Reidx q30) (q34 : (i : ShelfModel.Sample) → Flyer (q31 (q33.run i)).toScenery)
        (q35 : Rep q33.stage f q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q31 (q33.run i)) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q32 q33) :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ q34 q36 q35 :); have q38 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Sharp.discFactor (Stamp.m ρ.2.s
        (Scenery.n ρ.1.2.toScenery))) _ (fixed ℝ) _ q37 (@Transfer.tr_std q33.stage Type ℝ) :); (Transfer.doneBase q33.stage _ q38 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType q30 _ _ _ _
        (@Transfer.Prog.models_push q30 (PUnit.{1}) _ _ _ z.p _ q31 (@Transfer.Prog.models_empty q30) q32)) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 (Type 2) Production) q41 :)
      have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q52 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q50 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Flyer (q2 (q4.run (q6.run i))).toScenery) (q8 : Rep q6.stage f q7) => have q26 := (fun (q9 : Obj.El (fixed ℕ)) (q10 : Reidx q6.stage)
        (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q10.stage q9 q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q6.run (q10.run i))))
        (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ (fun i => q7 (q10.run i)) q14
        (@Rep.reidx _ _ _ f q7 q8 q10) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@s._proof_1 z f) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (s f) _ (fun i => (q7 (q10.run i)).s)
        (@Transfer.Prog.models_empty q10.stage) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q6.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q4) q6) q10) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2
        (q4.run (q6.run (q10.run i)))).toScenery) (@Transfer.Prog.models_empty q10.stage) q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 (sceneOf z.p)) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ q13 _ (fun i => (q2 (q4.run (q6.run (q10.run i)))).dial.n) q17 q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1 (s f) q13) _ q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q9) _ (@Transfer.Prog.models_push _ _ _ _ _ q9 _ q11 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std _ ℕ _)) q12) :);
        (Transfer.tr_eq _ _ (Slot.m (s f) q13) _ _ _ q23 q24 :) :); have q27 := (@Transfer.tr_ex q6.stage (fixed ℕ) (fun i => ℕ) ((fun k => Slot.m (s f) q13 = 2 ^ k : (Obj.El (fixed ℕ) → Prop)) :) (fun i k => Stamp.m (q7 i).s (q2 (q4.run
        (q6.run i))).dial.n = Nat.cast 2 ^ k :) (@Transfer.tr_std q6.stage Type ℕ) q26 :); have q49 := (fun (q28 : Reidx q6.stage) (q29 : (∀ (i : ShelfModel.Sample), ∃ k, Stamp.m (q7 (q28.run i)).s (q2 (q4.run (q6.run
        (q28.run i)))).dial.n = Nat.cast 2 ^ k :)) => have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q43) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx q3 q4) q6) q28)) (@Rep.reidx _ _ _ f q7 q8 q28)) :); have q45 := (Transfer.tr_eq _ _ (factor f) _ _ _ q44 (@Transfer.tr_std q28.stage ℝ 1) :);
        have q47 := (fun (q46 : ShelfModel.Sample) => q0 _ _ (q29 q46) :); (Transfer.doneBase q28.stage _ (Transfer.finish _ _ q45 q47) :) :); (Transfer.dischargeProof _ _ _ h _ q27 q49 :) :); (Transfer.discharge _ _
        (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.p q2 q3 q4))) q50 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q54 :)
      exact Transfer.doneClose _ _ q56); clear f exact_factor h; intro P f h); exact if_pos h

variable {f}

lemma Fit.mild (h : f.Fit) {t} (q : StageSize.R.Mod t) :
    StageSize.R.Mod (f.fare t) := by
  (set_option backward.isDefEq.respectTransparency false in
   have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
   let qq5 := Q 300000000
   let qq6 := Tropic.Step.zero qq4
   have qq8 := fun (qq2 : Tropic.Good qq4 false false qq5) => @Iff.mp (0 < qq5) (¬Tropic.Good qq4 true true qq5) (Tropic.Op.ltNot qq4 qq6 qq5) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero qq4 qq5 true qq2)
   let qq9 := Scale.v StageSize.R
   let qq10 := Tropic.Step.one qq4
   have qq11 := Tropic.Step.cmp_link qq4 qq9 qq5 qq10 (@And.right _ _ (@QS_cmp _)) qq8
   let qq12 := Slot.nu (s f)
   let qq13 := t * qq12
   let qq14 := Slot.self (s f)
   let qq15 := Playhouse.coeff z * qq14
   let qq16 := Slot.t (s f)
   let qq17 := qq16 * qq12
   let qq18 := factor f
   have qq19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let qq20 := NF.rd (Playhouse.k z) / 2
   let qq21 := qq18 * qq20
   let qq22 := qq17 * qq21
   let qq23 := qq13 + qq15 + qq22
   let qq24 := Slot.I (s f)
   let qq25 := HB.ell qq24
   let qq26 := qq16 * Slot.ell (s f)
   let qq27 := Slot.mu (s f) / Slot.a (s f)
   let qq28 := Slot.mu (s f) / Slot.b (s f)
   let qq29 := Tropic.Op.sub qq4 qq28 qq12
   have qq30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let qq31 := Tropic.Op.sub qq4 qq18 4
   let qq32 := Tropic.Op.sub qq4 qq12 qq27
   let qq33 := HB.a qq24
   let qq34 := qq16 * 2
   let qq35 := qq34 / Slot.a (s f)
   let qq36 := qq16 * qq35
   let qq37 := Tropic.Op.sub qq4 qq14 qq36
   let qq38 := Tropic.Op.inv qq4 2
   let qq39 : (Tropic.Basis qq4) := { base := 47, env := Tropic.fork qq4 19 (Tropic.fork qq4 9 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq23) (Tropic.fork qq4 2 (fun h => qq16) (Tropic.fork qq4 3
                                        (fun h => qq12) fun h => qq17))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => qq18) fun h => qq20) (Tropic.fork qq4 7 (fun h => qq21) (Tropic.fork qq4 8 (fun h => qq22) fun h => (Slot.a
                                        (s f))⁻¹)))) (Tropic.fork qq4 14 (Tropic.fork qq4 11 (Tropic.fork qq4 10 (fun h => NF.rd (Playhouse.k z)) fun h => qq25) (Tropic.fork qq4 12 (fun h => qq26) (Tropic.fork qq4 13 (fun h => qq27)
                                        fun h => qq29))) (Tropic.fork qq4 16 (Tropic.fork qq4 15 (fun h => qq31) fun h => qq13) (Tropic.fork qq4 17 (fun h => qq15) (Tropic.fork qq4 18 (fun h => qq13 + qq15) fun h => t)))))
                                        (Tropic.fork qq4 29 (Tropic.fork qq4 24 (Tropic.fork qq4 21 (Tropic.fork qq4 20 (fun h => Tropic.Op.sub qq4 qq10 qq25) fun h => qq32) (Tropic.fork qq4 22 (fun h => qq28) (Tropic.fork qq4 23 (fun h =>
     Tropic.Op.sub qq4 (HB.b qq24) qq33) fun h => qq33))) (Tropic.fork qq4 26 (Tropic.fork qq4 25 (fun h => HB.b qq24) fun h => qq34) (Tropic.fork qq4 27 (fun h => Playhouse.coeff z) (Tropic.fork qq4 28 (fun h => qq14) fun h => qq35))))
     (Tropic.fork qq4 34 (Tropic.fork qq4 31 (Tropic.fork qq4 30 (fun h => qq36) fun h => qq37) (Tropic.fork qq4 32 (fun h => qq17 / 2) (Tropic.fork qq4 33 (fun h => Tropic.Op.sub qq4 (qq17 / 2) qq14) fun h => Tropic.Step.cost qq4 qq9)))
     (Tropic.fork qq4 37 (Tropic.fork qq4 35 (fun h => qq9) (Tropic.fork qq4 36 (fun h => qq38) fun h => 2)) (Tropic.fork qq4 38 (fun h => Tropic.Op.sub qq4 2 qq9) (Tropic.fork qq4 39 (fun h => 4) fun h => Tropic.Op.sub qq4 qq10 qq18))))) }
   have qq40 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq4 qq39 0 qq10 47 rfl rfl)
   have qq41 := Tropic.Mag.ofUnit _ _ qq9 _ (Tropic.Mag.negUnit _ _ _ qq40)
   let qq44 := Tropic.Step.two qq4
   have qq45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq4 qq39 _ (@Tropic.Lin.radd qq4 qq39 qq13 _ (@Tropic.spot_intro qq4 qq39 16 qq13 47 rfl rfl) qq15 _ (@Tropic.spot_intro qq4 qq39 17 qq15 47 rfl rfl) _ _
     (@Tropic.spot_intro qq4 qq39 18 _ 47 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg qq4 qq39 _ (@Tropic.Lin.radd qq4 qq39 _ _ (@Tropic.spot_intro qq4 qq39 18 _ 47 rfl rfl) qq22 _ (@Tropic.spot_intro qq4 qq39 8 qq22 47 rfl rfl) qq23 _
     (Tropic.spot_intro qq4 qq39 1 qq23 47 rfl rfl) rfl))
   have qq49 := Tropic.Mag.times _ _ _ _ qq41 3
   have qq55 := Tropic.spot_intro qq4 qq39 9 ((Slot.a (s f))⁻¹) 47 rfl rfl
   have qq56 := And.left (@And.right _ _ (@And.left _ _ (@regional z f h)))
   have qq59 := fun (qq57 : Tropic.Good qq4 false false (Slot.a (s f))⁻¹) => @Iff.mp (0 < qq33) (¬Tropic.Good qq4 true true qq33) (Tropic.Op.ltNot qq4 qq6 qq33) (HB.a_pos qq24) (@Iff.mp _ _ (@Tropic.Step.inv_good qq4 qq33 _ rfl _ _)
     (@Tropic.Step.of_zero qq4 _ _ qq57))
   have qq60 := Tropic.Mag.weak _ _ _ _ _ _ qq55 _ _ (Tropic.spot_intro qq4 qq39 0 qq10 47 rfl rfl) qq56 qq59 (Tropic.Mag.rootMark qq4 qq9)
   have qq61 := And.right (@And.right _ _ (@And.left _ _ (@regional z f h)))
   have qq64 := fun (qq62 : Tropic.Good qq4 false false qq16) => @Iff.mp (0 < qq16) (¬Tropic.Good qq4 true true qq16) (Tropic.Op.ltNot qq4 qq6 qq16) (Slot.t_pos (s f)) (Tropic.Step.of_zero qq4 qq16 true qq62)
   have qq65 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq39 2 qq16 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 0 qq10 47 rfl rfl) qq61 qq64 (Tropic.Mag.rootMark qq4 qq9)
   have qq70 := fun (qq68 : Tropic.Good qq4 false false qq25) => @Iff.mp (0 < qq25) (¬Tropic.Good qq4 true true qq25) (Tropic.Op.ltNot qq4 qq6 qq25) (HB.ell_pos qq24) (Tropic.Step.of_zero qq4 qq25 true qq68)
   have qq71 := Tropic.Step.prod_nz qq4 qq16 qq25 qq26 rfl qq64 qq70
   have qq72 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq4 qq39 2 qq16 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 11 qq25 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 12 qq26 47 rfl rfl) rfl qq71
   have qq73 := Tropic.Step.prod_nz _ qq26 _ qq27 (Tropic.Op.divRow qq4 qq26 qq33) qq71 qq59
   have qq74 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq4 qq39 12 qq26 47 rfl rfl) _ _ qq55 _ _ (Tropic.spot_intro qq4 qq39 13 qq27 47 rfl rfl) (Tropic.Op.divRow qq4 qq26 qq33) qq73
   have qq76 := Tropic.Mag.ofUnit _ _ qq9 _ qq74
   have qq77 := Tropic.Mag.ofUnit _ _ qq9 _ qq72
   have qq80 := Tropic.Lin.ofZero _ _ false qq12 _ (@Tropic.Lin.rzNeg qq4 qq39 _ (@Tropic.Lin.radd qq4 qq39 qq32 _ (Tropic.spot_intro qq4 qq39 21 qq32 47 rfl rfl) qq27 _ (Tropic.spot_intro qq4 qq39 13 qq27 47 rfl rfl) qq12 _
     (Tropic.spot_intro qq4 qq39 3 qq12 47 rfl rfl) (@Tropic.Op.subRow qq4 qq12 qq27)))
   have qq87 := Tropic.Lin.ofZero _ _ true qq25 _ (@Tropic.Lin.rzNeg qq4 qq39 _ (@Tropic.Lin.radd qq4 qq39 _ _ (@Tropic.spot_intro qq4 qq39 20 _ 47 rfl rfl) qq25 _ (Tropic.spot_intro qq4 qq39 11 qq25 47 rfl rfl) qq10 _
     (Tropic.spot_intro qq4 qq39 0 qq10 47 rfl rfl) (@Tropic.Op.subRow qq4 qq10 qq25)))
   have qq91 := fun (qq89 : ¬Tropic.Good qq4 true false (Tropic.Op.sub qq4 qq10 qq25)) => @Iff.mp (qq25 < 1) _ (Tropic.Op.ltNot qq4 qq25 qq10) (Slot.ell_lt (s f)) (@Iff.mpr _ _ (@Tropic.Op.leSub qq4 qq10 qq25)
     (@Tropic.Step.sign_cover qq4 _ qq89))
   have qq92 := Tropic.Lin.ofGood _ _ _ qq25 _ _ _ (@Tropic.spot_intro qq4 qq39 20 _ 47 rfl rfl) (Classical.byContradiction qq91)
   have qq95 := fun (qq86 : ¬Tropic.Cmp qq4 qq44 qq25 qq10) => have qq88 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq4 qq39 0 qq10 47 rfl rfl) qq86 :); have qq93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 47 0))) qq88 (Tropic.Pack.spot (Nat.pow 47 20)) qq92 :); (Tropic.Lin.finish qq4 qq39 true qq25 true (Tropic.Pack.spot (Nat.pow 47 11)) (Tropic.spot_intro qq4 qq39 11 qq25 47 rfl rfl) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 20)) (Tropic.Pack.spot (Nat.pow 47 11))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 47 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0))) (Tropic.Pack.spot (Nat.pow 47 20))))
                                                                                            (Tropic.Lin.plus _ _ _ _ _ qq87 _ qq93) 0 (@Tropic.checked qq4 qq39 _ 47 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq4 qq6 qq25) (HB.ell_pos qq24)) :)
   have qq96 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq39 11 qq25 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 0 qq10 47 rfl rfl) (Classical.byContradiction qq95) qq70 (Tropic.Mag.twoMark qq4 qq9)
   have qq108 := Tropic.Lin.ofZero _ _ true qq32 _ (@Tropic.Lin.rzPlus qq4 qq39 _ (@Tropic.Lin.radd qq4 qq39 qq29 _ (@Tropic.spot_intro qq4 qq39 14 qq29 47 rfl rfl) qq12 _ (Tropic.spot_intro qq4 qq39 3 qq12 47 rfl rfl) qq28 _
     (@Tropic.spot_intro qq4 qq39 22 qq28 47 rfl rfl) (@Tropic.Op.subRow qq4 qq28 qq12)) _ (@Tropic.Lin.radd qq4 qq39 qq32 _ (Tropic.spot_intro qq4 qq39 21 qq32 47 rfl rfl) qq27 _ (Tropic.spot_intro qq4 qq39 13 qq27 47 rfl rfl) qq12 _
     (Tropic.spot_intro qq4 qq39 3 qq12 47 rfl rfl) (@Tropic.Op.subRow qq4 qq12 qq27)))
   have qq112 := fun (qq110 : ¬Tropic.Good qq4 true false qq16) => @Iff.mp (0 < qq16) (¬Tropic.Good qq4 true true qq16) (Tropic.Op.ltNot qq4 qq6 qq16) (Slot.t_pos (s f)) (Tropic.Step.sign_cover _ _ qq110)
   have qq115 := fun (qq113 : ¬Tropic.Good qq4 true false qq25) => @Iff.mp (0 < qq25) (¬Tropic.Good qq4 true true qq25) (Tropic.Op.ltNot qq4 qq6 qq25) (HB.ell_pos qq24) (Tropic.Step.sign_cover _ _ qq113)
   have qq116 := Tropic.Step.prod_sign qq4 qq16 qq25 qq26 rfl false false (Classical.byContradiction qq112) (Classical.byContradiction qq115)
   let qq118 := Tropic.Op.inv qq4 (HB.b qq24)
   have qq119 := Tropic.Lin.ofZero _ _ true qq33 _ (@Tropic.Lin.rzNeg qq4 qq39 _ (@Tropic.Lin.radd qq4 qq39 _ _ (@Tropic.spot_intro qq4 qq39 23 _ 47 rfl rfl) qq33 _ (Tropic.spot_intro qq4 qq39 24 qq33 47 rfl rfl) _ _
     (@Tropic.spot_intro qq4 qq39 25 _ 47 rfl rfl) (@Tropic.Op.subRow qq4 _ qq33)))
   have qq120 := Tropic.spot_intro qq4 qq39 25 (HB.b qq24) 47 rfl rfl
   have qq121 := Tropic.Step.inv_good qq4 (HB.b qq24) qq118 rfl true true
   have qq125 := fun (qq123 : ¬Tropic.Good qq4 true false (Tropic.Op.sub qq4 (HB.b qq24) qq33)) => Iff.mp (Tropic.Op.ltNot qq4 qq33 (HB.b qq24)) (HB.lt qq24) (@Iff.mpr _ _ (@Tropic.Op.leSub qq4 _ qq33) (@Tropic.Step.sign_cover qq4 _ qq123))
   have qq126 := Tropic.Lin.ofGood _ _ _ qq33 _ _ _ (@Tropic.spot_intro qq4 qq39 23 _ 47 rfl rfl) (Classical.byContradiction qq125)
   have qq129 := fun (qq117 : ¬Tropic.Good qq4 true false qq118) => have qq122 := (Tropic.Lin.ofGood _ _ _ qq33 _ _ _ qq120 (Iff.mp qq121 (Tropic.Step.sign_cover _ _ qq117)) :); have qq127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 47 25))) qq122 (Tropic.Pack.spot (Nat.pow 47 23)) qq126 :); (Tropic.Lin.finish qq4 qq39 true qq33 true (Tropic.Pack.spot (Nat.pow 47 24)) (Tropic.spot_intro qq4 qq39 24 qq33 47 rfl rfl) (Tropic.Pack.plus
                                                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 23)) (Tropic.Pack.spot (Nat.pow 47 24))) (Tropic.Pack.swap
                                                                                               (Tropic.Pack.spot (Nat.pow 47 25))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 25))) (Tropic.Pack.spot
                                                                                               (Nat.pow 47 23)))) (Tropic.Lin.plus _ _ _ _ _ qq119 _ qq127) 0 (@Tropic.checked qq4 qq39 _ 47 rfl rfl) (@Iff.mp _ _
     (Tropic.Op.ltNot qq4 qq6 qq33) (HB.a_pos qq24)) :)
   have qq130 := Tropic.Step.prod_sign qq4 qq26 qq118 qq28 (Tropic.Op.divRow qq4 qq26 (HB.b qq24)) false false qq116 (Classical.byContradiction qq129)
   have qq131 := fun (qq109 : Tropic.Promo qq4 false qq32 qq28) => Tropic.Step.promo_sign _ _ _ _ qq109 qq130
   have qq132 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq4 qq39 22 qq28 47 rfl rfl) qq131
   have qq133 := Tropic.Lin.plus _ _ _ _ _ qq108 (Tropic.Pack.spot (Nat.pow 47 22)) qq132
   have qq134 := @Iff.mp _ (Tropic.Good qq4 true true qq29) (Tropic.Op.leSub qq4 qq28 qq12) (@And.left _ _ (@Slot.nu_bounds _))
   have qq135 := Tropic.Lin.ofGood _ _ _ qq32 _ _ _ (Tropic.spot_intro qq4 qq39 14 qq29 47 rfl rfl) qq134
   have qq154 := Tropic.spot_intro qq4 qq39 27 (Playhouse.coeff z) 47 rfl rfl
   have qq164 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro qq4 qq39 32 _ 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 4 qq17 47 rfl rfl) _ _ (@Tropic.Op.scaleMul qq4 qq38 qq17 _ 2 1 (@Tropic.Op.flipMul qq4 qq17 qq38 _
     (@Tropic.Op.divRow qq4 qq17 _)) (@Tropic.Op.scaleInv qq4 _ 0 1 (@Tropic.Op.castRow qq4 2)))
   have qq165 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes qq4 qq39 _ (@Tropic.Lin.radd qq4 qq39 _ _ (@Tropic.spot_intro qq4 qq39 33 _ 47 rfl rfl) qq14 _ (@Tropic.spot_intro qq4 qq39 28 qq14 47 rfl rfl) _ _
     (@Tropic.spot_intro qq4 qq39 32 _ 47 rfl rfl) (@Tropic.Op.subRow qq4 _ qq14)) 2) _ (@Tropic.Lin.rzTimes qq4 qq39 _ (@Tropic.Lin.radd qq4 qq39 qq37 _ (Tropic.spot_intro qq4 qq39 31 qq37 47 rfl rfl) qq36 _
     (@Tropic.spot_intro qq4 qq39 30 qq36 47 rfl rfl) qq14 _ (@Tropic.spot_intro qq4 qq39 28 qq14 47 rfl rfl) (@Tropic.Op.subRow qq4 qq14 qq36)) 2)
   have qq166 := Tropic.Lin.ofZero _ _ true qq37 _ (Tropic.Lin.rzPlus _ _ _ qq164 _ qq165)
   have qq169 := Tropic.Lin.ofGood _ _ _ qq12 false _ _ (Tropic.spot_intro qq4 qq39 22 qq28 47 rfl rfl) qq130
   have qq170 := Tropic.Lin.ofGood _ _ _ qq12 _ _ _ (Tropic.spot_intro qq4 qq39 14 qq29 47 rfl rfl) qq134
   have qq171 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 22)) qq169 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 14))) qq170
   have qq172 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq4 qq39 _ qq12 _ (@Tropic.Lin.radd qq4 qq39 qq29 _ (Tropic.spot_intro qq4 qq39 14 qq29 47 rfl rfl) qq12 _ (Tropic.spot_intro qq4 qq39 3 qq12 47 rfl rfl) qq28 _
     (Tropic.spot_intro qq4 qq39 22 qq28 47 rfl rfl) (@Tropic.Op.subRow qq4 qq28 qq12))) _ qq171
   have qq174 := fun (qq168 : ¬Tropic.Good qq4 true false qq12) => Tropic.Lin.finish qq4 qq39 true qq12 false (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.spot_intro qq4 qq39 3 qq12 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 14)) (Tropic.Pack.spot (Nat.pow 47 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 22)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 22)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 47 14))))) qq172 0 (@Tropic.checked qq4 qq39 _ 47 rfl rfl) qq168
   have qq175 := Tropic.Step.prod_sign qq4 qq16 qq12 qq17 rfl false false (Classical.byContradiction qq112) (Classical.byContradiction qq174)
   have qq176 := fun (qq167 : Tropic.Promo qq4 false qq37 qq17) => Tropic.Step.promo_sign _ _ _ _ qq167 qq175
   have qq177 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq4 qq39 4 qq17 47 rfl rfl) qq176
   have qq178 := Tropic.Lin.plus _ _ _ _ _ qq166 (Tropic.Pack.spot (Nat.pow 47 4)) qq177
   have qq179 := Tropic.spot_intro qq4 qq39 33 (Tropic.Op.sub qq4 (qq17 / 2) qq14) 47 rfl rfl
   have qq180 := @Iff.mp _ (Tropic.Good qq4 true true (Tropic.Op.sub qq4 (qq17 / 2) qq14)) (@Tropic.Op.leSub qq4 _ qq14) (@And.left _ _ (@Slot.self_bounds _))
   have qq181 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 33))) (Tropic.Lin.ofGood _ _ _ qq37 _ _ _ qq179 qq180) 2
   have qq202 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul qq4 qq16 2 qq34 rfl) (Tropic.Op.castRow qq4 2)
   have qq203 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq4 qq39 26 qq34 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 2 qq16 47 rfl rfl) _ _ qq202
   have qq204 := Tropic.Lin.ofZero _ _ false qq34 _ (Tropic.Lin.rzNeg _ _ _ qq203)
   have qq246 := Tropic.checked qq4 qq39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 47 2)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2))) 2)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 26))) 1))) 47 rfl rfl
   have qq264 := Tropic.Mag.times _ _ _ _ qq41 5
   have qq276 := Tropic.spot_intro qq4 qq39 10 (NF.rd (Playhouse.k z)) 47 rfl rfl
   have qq278 := Tropic.Op.flipMul qq4 (NF.rd (Playhouse.k z)) qq38 qq20 (Tropic.Op.divRow qq4 (NF.rd (Playhouse.k z)) 2)
   have qq279 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow qq4 2)
   have qq280 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq4 qq39 6 qq20 47 rfl rfl) _ _ qq276 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ qq278 qq279)
   have qq281 := Tropic.Lin.ofZero _ _ false qq20 _ (Tropic.Lin.rzNeg _ _ _ qq280)
   have qq295 := Tropic.Lin.ofZero _ _ true qq12 _ (@Tropic.Lin.rzNeg qq4 qq39 _ (@Tropic.Lin.radd qq4 qq39 qq29 _ (Tropic.spot_intro qq4 qq39 14 qq29 47 rfl rfl) qq12 _ (Tropic.spot_intro qq4 qq39 3 qq12 47 rfl rfl) qq28 _
     (Tropic.spot_intro qq4 qq39 22 qq28 47 rfl rfl) (@Tropic.Op.subRow qq4 qq28 qq12)))
   have qq298 := Tropic.Lin.ofZero _ _ true qq28 _ (@Tropic.Lin.rzPlus qq4 qq39 _ (@Tropic.Lin.radd qq4 qq39 qq29 _ (Tropic.spot_intro qq4 qq39 14 qq29 47 rfl rfl) qq12 _ (Tropic.spot_intro qq4 qq39 3 qq12 47 rfl rfl) qq28 _
     (Tropic.spot_intro qq4 qq39 22 qq28 47 rfl rfl) (@Tropic.Op.subRow qq4 qq28 qq12)) _ (@Tropic.Lin.radd qq4 qq39 qq32 _ (Tropic.spot_intro qq4 qq39 21 qq32 47 rfl rfl) qq27 _ (Tropic.spot_intro qq4 qq39 13 qq27 47 rfl rfl) qq12 _
     (Tropic.spot_intro qq4 qq39 3 qq12 47 rfl rfl) (@Tropic.Op.subRow qq4 qq12 qq27)))
   have qq299 := Tropic.Lin.ofGood _ _ _ qq28 _ _ _ (Tropic.spot_intro qq4 qq39 14 qq29 47 rfl rfl) qq134
   have qq300 := Tropic.Lin.plus _ _ _ _ _ qq298 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 14))) qq299
   have qq302 := @Iff.mp _ (Tropic.Good qq4 true true qq32) (Tropic.Op.leSub qq4 qq12 qq27) (@And.right _ _ (@Slot.nu_bounds _))
   have qq303 := Tropic.Lin.ofGood _ _ _ qq28 _ _ _ (Tropic.spot_intro qq4 qq39 21 qq32 47 rfl rfl) qq302
   have qq310 := fun (qq306 : Tropic.Good qq4 false false qq118) => have qq307 := (Tropic.Lin.ofGood _ _ _ qq33 _ _ _ qq120 (@Iff.mp _ _ qq121 (@Tropic.Step.of_zero qq4 qq118 _ qq306)) :); have qq308 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 25))) qq307 (Tropic.Pack.spot (Nat.pow 47 23)) qq126 :);
     (Tropic.Lin.finish qq4 qq39 true qq33 true (Tropic.Pack.spot (Nat.pow 47 24)) (Tropic.spot_intro qq4 qq39 24 qq33 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 23))
        (Tropic.Pack.spot (Nat.pow 47 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 25))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 25))) (Tropic.Pack.spot (Nat.pow 47 23))))
        (Tropic.Lin.plus _ _ _ _ _ qq119 _ qq308) 0 (@Tropic.checked qq4 qq39 _ 47 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq4 qq6 qq33) (HB.a_pos qq24)) :)
   have qq312 := fun (qq305 : Tropic.Good qq4 true true qq28) => Tropic.Step.prod_nz _ qq26 _ qq28 (Tropic.Op.divRow qq4 qq26 (HB.b qq24)) qq71 qq310 (Tropic.Step.sign_zero _ _ qq130 qq305)
   have qq314 := fun (qq297 : ¬Tropic.Cmp qq4 qq44 qq28 qq27) => have qq301 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq4 qq39 13 qq27 47 rfl rfl) qq297 :); have qq304 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 47 13))) qq301 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 21))) qq303 :);
     (Tropic.Lin.finish qq4 qq39 true qq28 true (Tropic.Pack.spot (Nat.pow 47 22)) (Tropic.spot_intro qq4 qq39 22 qq28 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 47 14)) (Tropic.Pack.spot (Nat.pow 47 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 21)) (Tropic.Pack.spot (Nat.pow 47 13))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 47 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 21)))))
        (Tropic.Lin.plus _ _ _ _ _ qq300 _ qq304) 0 (@Tropic.checked qq4 qq39 _ 47 rfl rfl) qq312 :)
   have qq315 := Tropic.Step.prod_nz _ qq26 _ qq28 (Tropic.Op.divRow qq4 qq26 (HB.b qq24)) qq71 qq310
   have qq316 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq39 22 qq28 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 13 qq27 47 rfl rfl) (Classical.byContradiction qq314) qq315 (Tropic.Mag.twoMark qq4 qq9)
   have qq326 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq4 qq39 15 qq31 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 39 4 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 5 qq18 47 rfl rfl) (Tropic.Op.subRow qq4 qq18 4)
   have qq327 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq4 qq39 _ (@Tropic.Lin.rscale qq4 qq39 _ _ (@Tropic.spot_intro qq4 qq39 39 _ 47 rfl rfl) qq10 _ (Tropic.spot_intro qq4 qq39 0 qq10 47 rfl rfl) 1 4
     (@Tropic.Op.castRow qq4 4))) _ qq326
   have qq328 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes qq4 qq39 _ (@Tropic.Lin.rscale qq4 qq39 qq38 _ (@Tropic.spot_intro qq4 qq39 36 qq38 47 rfl rfl) qq10 _ (Tropic.spot_intro qq4 qq39 0 qq10 47 rfl rfl) 2 1 qq279) 4) _ qq327
   have qq330 := Tropic.spot_intro qq4 qq39 34 (Tropic.Step.cost qq4 qq9) 47 rfl rfl
   have qq331 := Tropic.Mag.marked _ _ _ _ _ qq330 (Tropic.Mag.rootMark qq4 qq9)
   have qq332 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq41 4) _ qq331
   have qq334 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq4 qq39 37 2 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 0 qq10 47 rfl rfl) _ _ (Tropic.Op.castRow qq4 2)
   have qq335 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes qq4 qq39 _ (@Tropic.Lin.rzNeg qq4 qq39 _ (@Tropic.Lin.rscale qq4 qq39 qq38 _ (Tropic.spot_intro qq4 qq39 36 qq38 47 rfl rfl) qq10 _
     (Tropic.spot_intro qq4 qq39 0 qq10 47 rfl rfl) 2 1 qq279)) 2) _ (@Tropic.Lin.radd qq4 qq39 _ _ (@Tropic.spot_intro qq4 qq39 38 _ 47 rfl rfl) qq9 _ (Tropic.spot_intro qq4 qq39 35 qq9 47 rfl rfl) _ _
     (Tropic.spot_intro qq4 qq39 37 2 47 rfl rfl) (@Tropic.Op.subRow qq4 _ qq9))
   have qq336 := Tropic.Lin.ofZero _ _ true qq38 _ (Tropic.Lin.rzPlus _ _ _ qq334 _ qq335)
   have qq338 := Tropic.spot_intro qq4 qq39 38 (Tropic.Op.sub qq4 2 qq9) 47 rfl rfl
   have qq339 := @Iff.mp _ (Tropic.Good qq4 true true (Tropic.Op.sub qq4 2 qq9)) (Tropic.Op.leSub qq4 2 qq9) (Scale.two_le (QS 300000000))
   have qq342 := fun (qq333 : ¬Tropic.Promo qq4 true qq38 qq9) => have qq337 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq4 qq39 35 qq9 47 rfl rfl) qq333 :); have qq340 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 47 35))) qq337 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 38))) (Tropic.Lin.ofGood _ _ _ qq38 _ _ _ qq338 qq339) :);
     (Tropic.Lin.finish qq4 qq39 true qq38 true (Tropic.Pack.spot (Nat.pow 47 36)) (Tropic.spot_intro qq4 qq39 36 qq38 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 47 37)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 36)) 2)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 0)) 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 38)) (Tropic.Pack.spot (Nat.pow 47 35))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 47 37)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 38))))) (Tropic.Lin.plus _ _ _ _ _ qq336 _ qq340) 3 (@Tropic.checked qq4 qq39 _ 47 rfl rfl)
        (Tropic.Op.scalePos _ _ _ _ qq279) :)
   have qq343 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq342)
   have qq346 := fun (qq344 : Tropic.Good qq4 false false qq38) => Tropic.Op.scalePos _ _ _ _ qq279 (Tropic.Step.of_zero _ _ true qq344)
   have qq347 := Tropic.Mag.weak _ _ _ qq44 _ _ (Tropic.spot_intro qq4 qq39 35 qq9 47 rfl rfl) _ _ qq330 (Tropic.Step.cost_lb qq4 qq9) (Tropic.Step.cmp_link _ qq44 _ _ qq343 qq346) (Tropic.Mag.twoMark qq4 qq9)
   have qq371 := Tropic.Lin.ofZero _ _ true qq31 _ (@Tropic.Lin.rzPlus qq4 qq39 _ (@Tropic.Lin.radd qq4 qq39 _ _ (@Tropic.spot_intro qq4 qq39 40 _ 47 rfl rfl) qq18 _ (Tropic.spot_intro qq4 qq39 5 qq18 47 rfl rfl) qq10 _
     (Tropic.spot_intro qq4 qq39 0 qq10 47 rfl rfl) (@Tropic.Op.subRow qq4 qq10 qq18)) _ qq327)
   have qq374 := Tropic.spot_intro qq4 qq39 40 (Tropic.Op.sub qq4 qq10 qq18) 47 rfl rfl
   have qq375 := @Iff.mp (1 ≤ qq18) (Tropic.Good qq4 true true (Tropic.Op.sub qq4 qq10 qq18)) (Tropic.Op.leSub qq4 qq10 qq18) (And.left (@mult z f))
   have qq407 := fun (qq403 : ¬Tropic.Cmp qq4 qq44 qq38 qq10) => have qq404 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq4 qq39 0 qq10 47 rfl rfl) qq403 :); have qq405 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero qq4 qq39 _ qq38 _ (@Tropic.Lin.rzNeg qq4 qq39 _ (@Tropic.Lin.rscale qq4 qq39 qq38 _ (Tropic.spot_intro qq4 qq39 36 qq38 47 rfl rfl) qq10 _ (Tropic.spot_intro qq4 qq39 0 qq10 47 rfl rfl) 2 1 qq279)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0))) qq404 :); (Tropic.Lin.finish qq4 qq39 true qq38 true (Tropic.Pack.spot (Nat.pow 47 36)) (Tropic.spot_intro qq4 qq39 36 qq38 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 36)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 0)) 1)))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 47 0)))) qq405 1 (@Tropic.checked qq4 qq39 _ 47 rfl rfl) (Tropic.Op.scalePos _ _ _ _ qq279) :)
   have qq408 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq39 36 qq38 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 0 qq10 47 rfl rfl) (Classical.byContradiction qq407) qq346 (Tropic.Mag.twoMark qq4 qq9)
   have qq410 := Tropic.Lin.ofZero _ _ true qq29 _ (@Tropic.Lin.rzPlus qq4 qq39 _ (@Tropic.Lin.radd qq4 qq39 qq29 _ (Tropic.spot_intro qq4 qq39 14 qq29 47 rfl rfl) qq12 _ (Tropic.spot_intro qq4 qq39 3 qq12 47 rfl rfl) qq28 _
     (Tropic.spot_intro qq4 qq39 22 qq28 47 rfl rfl) (@Tropic.Op.subRow qq4 qq28 qq12)) _ (@Tropic.Lin.radd qq4 qq39 qq32 _ (Tropic.spot_intro qq4 qq39 21 qq32 47 rfl rfl) qq27 _ (Tropic.spot_intro qq4 qq39 13 qq27 47 rfl rfl) qq12 _
     (Tropic.spot_intro qq4 qq39 3 qq12 47 rfl rfl) (@Tropic.Op.subRow qq4 qq12 qq27)))
   have qq411 := Tropic.Lin.ofGood _ _ _ qq29 false _ _ (Tropic.spot_intro qq4 qq39 22 qq28 47 rfl rfl) qq130
   have qq412 := Tropic.Lin.plus _ _ _ _ _ qq410 (Tropic.Pack.spot (Nat.pow 47 22)) qq411
   have qq414 := Tropic.Lin.ofGood _ _ _ qq29 _ _ _ (Tropic.spot_intro qq4 qq39 21 qq32 47 rfl rfl) qq302
   have qq451 := Tropic.checked qq4 qq39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0))) 5) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 2)) (Tropic.Pack.spot (Nat.pow 47 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 5)) (Tropic.Pack.spot (Nat.pow 47 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 47 4)) (Tropic.Pack.spot (Nat.pow 47 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 47 9)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 47 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 2)) (Tropic.Pack.spot (Nat.pow 47 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 12)) (Tropic.Pack.spot (Nat.pow 47 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 47 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 11)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 47 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 47 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 15)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 47 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 14))))))))) 47 rfl rfl
   have qq453 := fun (qq1 : ¬Scale.Mod StageSize.R (fare f t)) => have qq149 := (fun (qq46 : Tropic.Cmp qq4 qq44 qq23 qq13) => have qq47 := (Tropic.Step.cmp_link _ _ _ _ qq46 (Tropic.Step.cmp_z qq4 qq9 qq23 qq10 qq1) :);
     have qq48 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq4 qq39 19 t 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 3 qq12 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 16 qq13 47 rfl rfl) rfl qq47 :);
     have qq50 := (Tropic.Mag.ofUnit _ _ qq9 _ qq48 :); have qq53 := (fun (qq51 : Tropic.Good qq4 false false t) => Tropic.Step.cmp_link _ _ _ _ qq46 (Tropic.Step.cmp_z qq4 qq9 qq23 qq10 qq1)
     (Tropic.Step.prod_left qq4 t qq12 qq13 rfl qq51) :); have qq54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq39 19 t 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 0 qq10 47 rfl rfl) q qq53 (Tropic.Mag.rootMark qq4 qq9) :);
     have qq66 := (Tropic.Mag.plus _ _ _ _ qq54 _ (Tropic.Mag.plus _ _ _ _ qq60 _ qq65) :); have qq67 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq49 _ qq50) _ qq66 :); have qq75 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq4 qq39 1 qq23 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 16 qq13 47 rfl rfl) qq46 (Tropic.Step.cmp_z qq4 qq9 qq23 qq10 qq1) (Tropic.Mag.twoMark qq4 qq9) :); have qq78 := (Tropic.Mag.plus _ _ _ _ qq76 _ qq75 :);
     have qq84 := (fun (qq82 : Tropic.Good qq4 false false qq12) => Tropic.Step.cmp_link _ _ _ _ qq46 (Tropic.Step.cmp_z qq4 qq9 qq23 qq10 qq1) (Tropic.Step.prod_right qq4 t qq12 qq13 rfl qq82) :); have qq100 := (fun
     (qq81 : Tropic.Cmp qq4 qq44 qq12 qq27) => have qq85 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq39 3 qq12 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 13 qq27 47 rfl rfl) qq81 qq84 (Tropic.Mag.twoMark qq4 qq9) :);
     have qq97 := (Tropic.Mag.plus _ _ _ _ qq75 _ (Tropic.Mag.plus _ _ _ _ qq85 _ qq96) :); have qq98 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq4 qq39 qq9 _ qq77 _ qq76) _ qq97 :); have qq99 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq4 qq39 0 qq10 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 1 qq23 47 rfl rfl) qq1 qq11 _ (Tropic.Mag.plus _ _ _ _ qq67 _ qq98) (@Tropic.checked qq4 qq39 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ qq99 :) :);
     have qq101 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq4 qq39 13 qq27 47 rfl rfl) qq100 :); have qq105 := (fun (qq79 : ¬Tropic.Cmp qq4 qq44 qq12 qq32) => have qq102 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro qq4 qq39 21 qq32 47 rfl rfl) qq79 :); have qq103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 13)) qq101 (Tropic.Pack.spot (Nat.pow 47 21)) qq102 :); (Tropic.Lin.finish qq4 qq39 false qq12 false
     (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.spot_intro qq4 qq39 3 qq12 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 21)) (Tropic.Pack.spot (Nat.pow 47 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 13)) (Tropic.Pack.spot (Nat.pow 47 21)))) (Tropic.Lin.plus _ _ _ _ _ qq80 _ qq103) 0
     (@Tropic.checked qq4 qq39 _ 47 rfl rfl) qq84 :) :); have qq106 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq39 3 qq12 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 21 qq32 47 rfl rfl) (Classical.byContradiction qq105) qq84
     (Tropic.Mag.twoMark qq4 qq9) :); have qq141 := (fun (qq138 : Tropic.Good qq4 true false qq32) => have qq139 := (Tropic.Step.sign_zero _ _ qq138 (@Iff.mp _ _ (@Tropic.Op.leSub qq4 qq12 qq27) (@And.right _ _ (@Slot.nu_bounds _))) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq105) qq84 qq139 :) :); have qq143 := (fun (qq107 : ¬Tropic.Cmp qq4 qq44 qq32 qq27) => have qq136 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro qq4 qq39 13 qq27 47 rfl rfl) qq107 :); have qq137 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 14))) qq135 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13))) qq136 :);
     (Tropic.Lin.finish qq4 qq39 true qq32 false (Tropic.Pack.spot (Nat.pow 47 21)) (Tropic.spot_intro qq4 qq39 21 qq32 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 47 14)) (Tropic.Pack.spot (Nat.pow 47 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 21)) (Tropic.Pack.spot (Nat.pow 47 13))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 47 3))))) (Tropic.Pack.spot (Nat.pow 47 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13)))))
     (Tropic.Lin.plus _ _ _ _ _ qq133 _ qq137) 0 (@Tropic.checked qq4 qq39 _ 47 rfl rfl) qq141 :) :); have qq144 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq105) qq84 :); have qq145 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq4 qq39 21 qq32 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 13 qq27 47 rfl rfl) (Classical.byContradiction qq143) qq144 (Tropic.Mag.twoMark qq4 qq9) :); have qq146 := (Tropic.Mag.plus _ _ _ _ qq106 _
     (Tropic.Mag.plus _ _ _ _ qq96 _ qq145) :); have qq147 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq77 _ qq78) _ qq146 :); have qq148 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq39 0 qq10 47 rfl rfl) _ _
     (Tropic.spot_intro qq4 qq39 1 qq23 47 rfl rfl) qq1 qq11 _ (Tropic.Mag.plus _ _ _ _ qq67 _ qq147) (@Tropic.checked qq4 qq39 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ qq148 :) :); have qq150 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro qq4 qq39 16 qq13 47 rfl rfl) qq149 :); have qq151 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq23 _ qq45) (Tropic.Pack.spot (Nat.pow 47 16)) qq150 :); have qq254 := (fun
     (qq152 : Tropic.Cmp qq4 qq44 qq23 qq15) => have qq153 := (Tropic.Mag.plus _ _ _ _ qq49 _ (@Tropic.Mag.ofUnit qq4 qq39 qq9 _ (@Tropic.Mag.ofMul qq4 qq39 _ _ (@Tropic.spot_intro qq4 qq39 27 _ 47 rfl rfl) qq14 _
     (@Tropic.spot_intro qq4 qq39 28 qq14 47 rfl rfl) qq15 _ (Tropic.spot_intro qq4 qq39 17 qq15 47 rfl rfl) rfl (@Tropic.Step.cmp_link qq4 qq44 qq23 qq15 qq152 (Tropic.Step.cmp_z qq4 qq9 qq23 qq10 qq1)))) :); have qq158 := (fun
     (qq155 : Tropic.Good qq4 false false (Playhouse.coeff z)) => have qq156 := (Tropic.Step.prod_left qq4 (Playhouse.coeff z) qq14 qq15 rfl qq155 :); (Tropic.Step.cmp_link _ _ _ _ qq152
     (Tropic.Step.cmp_z qq4 qq9 qq23 qq10 qq1) qq156 :) :); have qq159 := (Tropic.Mag.weak _ _ _ qq44 _ _ qq154 _ _ (Tropic.spot_intro qq4 qq39 0 qq10 47 rfl rfl) (Playhouse.coefficient z) qq158 (Tropic.Mag.twoMark qq4 qq9) :);
     have qq160 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq4 qq39 qq9 _ qq65 2) _ qq159 :); have qq161 := (Tropic.Mag.plus _ _ _ _ qq153 _ (Tropic.Mag.plus _ _ _ _ qq60 _ qq160) :); have qq192 := (fun
     (qq189 : Tropic.Good qq4 false false qq14) => have qq190 := (Tropic.Step.prod_right qq4 (Playhouse.coeff z) qq14 qq15 rfl qq189 :); (Tropic.Step.cmp_link _ _ _ _ qq152 (Tropic.Step.cmp_z qq4 qq9 qq23 qq10 qq1) qq190 :) :);
     have qq199 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq39 1 qq23 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 17 qq15 47 rfl rfl) qq152 (Tropic.Step.cmp_z qq4 qq9 qq23 qq10 qq1) (Tropic.Mag.twoMark qq4 qq9) :);
     have qq217 := (fun (qq187 : Tropic.Cmp qq4 qq44 qq14 qq36) => have qq194 := (fun (qq188 : Tropic.Good qq4 false false qq35) => have qq193 := (Tropic.Step.prod_right qq4 qq16 qq35 qq36 rfl qq188 :);
     (Tropic.Step.cmp_link _ _ _ _ qq187 qq192 qq193 :) :); have qq195 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq4 qq39 26 qq34 47 rfl rfl) _ _ qq55 _ _ (Tropic.spot_intro qq4 qq39 29 qq35 47 rfl rfl)
     (Tropic.Op.divRow qq4 qq34 qq33) qq194 :); have qq196 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq4 qq39 2 qq16 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 29 qq35 47 rfl rfl) _ _
     (Tropic.spot_intro qq4 qq39 30 qq36 47 rfl rfl) rfl (Tropic.Step.cmp_link _ _ _ _ qq187 qq192) :); have qq197 := (Tropic.Mag.ofUnit _ _ qq9 _ qq195 :); have qq198 := (Tropic.Mag.ofUnit _ _ qq9 _ qq196 :);
     have qq200 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq39 28 qq14 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 30 qq36 47 rfl rfl) qq187 qq192 (Tropic.Mag.twoMark qq4 qq9) :); have qq210 := (fun
     (qq207 : Tropic.Good qq4 false false qq34) => have qq208 := (Tropic.Step.prod_left qq4 qq34 ((Slot.a (s f))⁻¹) qq35 (Tropic.Op.divRow qq4 qq34 qq33) qq207 :); have qq209 := (Tropic.Step.prod_right qq4 qq16 qq35 qq36 rfl qq208 :);
     (Tropic.Step.cmp_link _ _ _ _ qq187 qq192 qq209 :) :); have qq212 := (fun (qq201 : ¬Tropic.Cmp qq4 qq44 qq34 qq16) => have qq205 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq4 qq39 2 qq16 47 rfl rfl) qq201 :);
     have qq206 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2))) qq205 2 :); (Tropic.Lin.finish qq4 qq39 false qq34 true (Tropic.Pack.spot (Nat.pow 47 26)) (Tropic.spot_intro qq4 qq39 26 qq34 47 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 2)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 47 2))) 2)) (Tropic.Lin.plus _ _ _ _ _ qq204 _ qq206) 0 (@Tropic.checked qq4 qq39 _ 47 rfl rfl) qq210 :) :); have qq213 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq39 26 qq34 47 rfl rfl) _ _
     (Tropic.spot_intro qq4 qq39 2 qq16 47 rfl rfl) (Classical.byContradiction qq212) qq210 (Tropic.Mag.twoMark qq4 qq9) :); have qq214 := (Tropic.Mag.plus _ _ _ _ qq199 _ (Tropic.Mag.plus _ _ _ _ qq200 _ qq213) :);
     have qq215 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq197 _ qq198) _ qq214 :); have qq216 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq39 0 qq10 47 rfl rfl) _ _
     (Tropic.spot_intro qq4 qq39 1 qq23 47 rfl rfl) qq1 qq11 _ (Tropic.Mag.plus _ _ _ _ qq161 _ qq215) (@Tropic.checked qq4 qq39 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ qq216 :) :); have qq218 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro qq4 qq39 30 qq36 47 rfl rfl) qq217 :); have qq223 := (fun (qq186 : ¬Tropic.Cmp qq4 qq44 qq14 qq37) => have qq219 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq4 qq39 31 qq37 47 rfl rfl) qq186 :);
     have qq220 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 30))) qq218 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 31))) qq219 :); have qq221 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero qq4 qq39 _ qq14 _ (@Tropic.Lin.radd qq4 qq39 qq37 _ (Tropic.spot_intro qq4 qq39 31 qq37 47 rfl rfl) qq36 _ (Tropic.spot_intro qq4 qq39 30 qq36 47 rfl rfl) qq14 _ (Tropic.spot_intro qq4 qq39 28 qq14 47 rfl rfl)
     (@Tropic.Op.subRow qq4 qq14 qq36))) _ qq220 :); (Tropic.Lin.finish qq4 qq39 false qq14 true (Tropic.Pack.spot (Nat.pow 47 28)) (Tropic.spot_intro qq4 qq39 28 qq14 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 47 31)) (Tropic.Pack.spot (Nat.pow 47 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 28)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 30))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 47 31))))) qq221 0 (@Tropic.checked qq4 qq39 _ 47 rfl rfl) qq192 :) :); have qq226 := (fun (qq185 : Tropic.Good qq4 true false qq37) => have qq224 := (Tropic.Step.sign_zero _ _ qq185 (@Iff.mp _ _
     (@Tropic.Op.leSub qq4 qq14 qq36) (@And.right _ _ (@Slot.self_bounds _))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq223) qq192 qq224 :) :); have qq228 := (fun (qq163 : ¬Tropic.Promo qq4 true qq37 qq36) =>
     have qq182 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq4 qq39 30 qq36 47 rfl rfl) qq163 :); have qq183 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 30))) qq182 2 :);
     have qq184 := (Tropic.Lin.plus _ _ _ _ _ qq178 _ (Tropic.Lin.plus _ _ _ _ _ qq181 _ qq183) :); (Tropic.Lin.finish qq4 qq39 true qq37 false (Tropic.Pack.spot (Nat.pow 47 31)) (Tropic.spot_intro qq4 qq39 31 qq37 47 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 32)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 4)) 1))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 33)) (Tropic.Pack.spot (Nat.pow 47 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 32)))) 2) (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 31)) (Tropic.Pack.spot (Nat.pow 47 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 28)))) 2))) (Tropic.Pack.spot (Nat.pow 47 4))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 33))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 30))) 2))) qq184 1 (@Tropic.checked qq4 qq39 _ 47 rfl rfl) qq226 :) :);
     have qq229 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq228) :); have qq230 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq223) qq192 :); have qq233 := (fun (qq162 : Tropic.Good qq4 false false qq35) =>
     have qq231 := (Tropic.Step.prod_right qq4 qq16 qq35 qq36 rfl qq162 :); (Tropic.Step.cmp_link _ qq44 _ _ qq229 qq230 qq231 :) :); have qq234 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq4 qq39 26 qq34 47 rfl rfl) _ _ qq55 _ _
     (Tropic.spot_intro qq4 qq39 29 qq35 47 rfl rfl) (Tropic.Op.divRow qq4 qq34 qq33) qq233 :); have qq235 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 qq39 qq9 _ (@Tropic.Mag.ofMul qq4 qq39 qq16 _
     (Tropic.spot_intro qq4 qq39 2 qq16 47 rfl rfl) qq35 _ (Tropic.spot_intro qq4 qq39 29 qq35 47 rfl rfl) qq36 _ (Tropic.spot_intro qq4 qq39 30 qq36 47 rfl rfl) rfl (@Tropic.Step.cmp_link qq4 qq44 qq37 qq36 qq229 qq230))) _ qq199 :);
     have qq236 := (Tropic.Mag.ofUnit _ _ qq9 _ qq234 :); have qq237 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq39 28 qq14 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 31 qq37 47 rfl rfl) (Classical.byContradiction qq223) qq192
     (Tropic.Mag.twoMark qq4 qq9) :); have qq243 := (fun (qq239 : Tropic.Good qq4 false false qq34) => have qq240 := (Tropic.Step.prod_left qq4 qq34 ((Slot.a (s f))⁻¹) qq35 (Tropic.Op.divRow qq4 qq34 qq33) qq239 :);
     have qq241 := (Tropic.Step.prod_right qq4 qq16 qq35 qq36 rfl qq240 :); (Tropic.Step.cmp_link _ qq44 _ _ qq229 qq230 qq241 :) :); have qq248 := (fun (qq238 : ¬Tropic.Cmp qq4 qq44 qq34 qq16) =>
     have qq244 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq4 qq39 2 qq16 47 rfl rfl) qq238 :); have qq245 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2))) qq244 2 :);
     (Tropic.Lin.finish qq4 qq39 false qq34 true (Tropic.Pack.spot (Nat.pow 47 26)) (Tropic.spot_intro qq4 qq39 26 qq34 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 47 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 2)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2))) 2)) (Tropic.Lin.plus _ _ _ _ _ qq204 _ qq245) 0 qq246 qq243 :) :);
     have qq249 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq39 26 qq34 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 2 qq16 47 rfl rfl) (Classical.byContradiction qq248) qq243 (Tropic.Mag.twoMark qq4 qq9) :);
     have qq250 := (Tropic.Mag.weak _ _ _ qq44 _ _ (Tropic.spot_intro qq4 qq39 31 qq37 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 30 qq36 47 rfl rfl) qq229 qq230 (Tropic.Mag.twoMark qq4 qq9) :);
     have qq251 := (Tropic.Mag.plus _ _ _ _ qq237 _ (Tropic.Mag.plus _ _ _ _ qq249 _ qq250) :); have qq252 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq236 _ qq235) _ qq251 :); have qq253 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq4 qq39 0 qq10 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 1 qq23 47 rfl rfl) qq1 qq11 _ (Tropic.Mag.plus _ _ _ _ qq161 _ qq252) (@Tropic.checked qq4 qq39 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ qq253 :) :);
     have qq255 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq4 qq39 17 qq15 47 rfl rfl) qq254 :); have qq259 := (fun (qq43 : ¬Tropic.Cmp qq4 qq44 qq23 qq22) => have qq256 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro qq4 qq39 8 qq22 47 rfl rfl) qq43 :); have qq257 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 17)) qq255 (Tropic.Pack.spot (Nat.pow 47 8)) qq256 :); (Tropic.Lin.finish qq4 qq39 false qq23 false
     (Tropic.Pack.spot (Nat.pow 47 1)) (Tropic.spot_intro qq4 qq39 1 qq23 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 16))
     (Tropic.Pack.spot (Nat.pow 47 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 18))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 18)) (Tropic.Pack.spot (Nat.pow 47 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 47 1)))))) (Tropic.Pack.spot (Nat.pow 47 16))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 17)) (Tropic.Pack.spot (Nat.pow 47 8)))) (Tropic.Lin.plus _ _ _ _ _ qq151 _ qq257) 0
     (@Tropic.checked qq4 qq39 _ 47 rfl rfl) (Tropic.Step.cmp_z qq4 qq9 qq23 qq10 qq1) :) :); have qq262 := (fun (qq42 : Tropic.Good qq4 false false qq17) => have qq260 := (Tropic.Step.prod_left qq4 qq17 qq21 qq22 rfl qq42 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq259) (Tropic.Step.cmp_z qq4 qq9 qq23 qq10 qq1) qq260 :) :); have qq263 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq4 qq39 2 qq16 47 rfl rfl) _ _
     (Tropic.spot_intro qq4 qq39 3 qq12 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 4 qq17 47 rfl rfl) rfl qq262 :); have qq265 := (Tropic.Mag.ofUnit _ _ qq9 _ qq263 :); have qq269 := (fun (qq266 : Tropic.Good qq4 false false qq21) =>
     have qq267 := (Tropic.Step.prod_right qq4 qq17 qq21 qq22 rfl qq266 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq259) (Tropic.Step.cmp_z qq4 qq9 qq23 qq10 qq1) qq267 :) :); have qq270 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro qq4 qq39 5 qq18 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 6 qq20 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 7 qq21 47 rfl rfl) rfl qq269 :); have qq271 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction qq259) (Tropic.Step.cmp_z qq4 qq9 qq23 qq10 qq1) :); have qq272 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq4 qq39 4 qq17 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 7 qq21 47 rfl rfl) _ _
     (Tropic.spot_intro qq4 qq39 8 qq22 47 rfl rfl) rfl qq271 :); have qq273 := (Tropic.Mag.ofUnit _ _ qq9 _ qq270 :); have qq274 := (Tropic.Mag.ofUnit _ _ qq9 _ qq272 :); have qq275 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ qq264 _ qq265) _ (Tropic.Mag.plus _ _ _ _ qq273 _ qq274) :); have qq288 := (fun (qq284 : Tropic.Good qq4 false false qq20) => have qq285 := (Tropic.Step.prod_right qq4 qq18 qq20 qq21 rfl qq284 :);
     have qq286 := (Tropic.Step.prod_right qq4 qq17 qq21 qq22 rfl qq285 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq259) (Tropic.Step.cmp_z qq4 qq9 qq23 qq10 qq1) qq286 :) :); have qq290 := (fun
     (qq277 : ¬Tropic.Cmp qq4 qq44 qq20 (NF.rd (Playhouse.k z))) => have qq282 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq276 qq277 :); have qq283 := (Tropic.Lin.plus _ _ _ _ _ qq281 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 47 10))) qq282 :); (Tropic.Lin.finish qq4 qq39 false qq20 true (Tropic.Pack.spot (Nat.pow 47 6)) (Tropic.spot_intro qq4 qq39 6 qq20 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 47 6)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 10)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 10)))) qq283 1 (@Tropic.checked qq4 qq39 _ 47 rfl rfl) qq288 :) :);
     have qq291 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq290) qq288 :); have qq292 := (Tropic.Mag.weak _ _ _ _ _ _ qq276 _ _ (Tropic.spot_intro qq4 qq39 0 qq10 47 rfl rfl) (And.right (Playhouse.disc z)) qq291
     (Tropic.Mag.rootMark qq4 qq9) :); have qq293 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq4 qq39 qq9 _ qq60 _ (@Tropic.Mag.times qq4 qq39 qq9 _ qq65 2)) _ (Tropic.Mag.plus _ _ _ _ qq292 _ qq77) :);
     have qq317 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq4 qq39 qq9 _ qq76 _ (@Tropic.Mag.weak qq4 qq39 qq9 qq44 qq23 _ (Tropic.spot_intro qq4 qq39 1 qq23 47 rfl rfl) qq22 _ (Tropic.spot_intro qq4 qq39 8 qq22 47 rfl rfl)
     (Classical.byContradiction qq259) (Tropic.Step.cmp_z qq4 qq9 qq23 qq10 qq1) (Tropic.Mag.twoMark qq4 qq9))) _ (Tropic.Mag.plus _ _ _ _ qq96 _ qq316) :); have qq318 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq4 qq39 6 qq20 47 rfl rfl) _ _ qq276 (Classical.byContradiction qq290) qq288 (Tropic.Mag.twoMark qq4 qq9) :); have qq323 := (fun (qq319 : Tropic.Good qq4 false false qq12) =>
     have qq320 := (Tropic.Step.prod_right qq4 qq16 qq12 qq17 rfl qq319 :); have qq321 := (Tropic.Step.prod_left qq4 qq17 qq21 qq22 rfl qq320 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq259)
     (Tropic.Step.cmp_z qq4 qq9 qq23 qq10 qq1) qq321 :) :); have qq348 := (Tropic.Mag.plus _ _ _ _ qq332 _ (Tropic.Mag.plus _ _ _ _ qq347 _ qq265) :); have qq349 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq273 _ qq274) _
     (@Tropic.Mag.plus qq4 qq39 qq9 _ qq60 _ (@Tropic.Mag.plus qq4 qq39 qq9 _ (@Tropic.Mag.times qq4 qq39 qq9 _ qq65 2) _ qq292)) :); have qq354 := (fun (qq350 : Tropic.Good qq4 false false qq18) =>
     have qq351 := (Tropic.Step.prod_left qq4 qq18 qq20 qq21 rfl qq350 :); have qq352 := (Tropic.Step.prod_right qq4 qq17 qq21 qq22 rfl qq351 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq259)
     (Tropic.Step.cmp_z qq4 qq9 qq23 qq10 qq1) qq352 :) :); have qq388 := (fun (qq296 : Tropic.Cmp qq4 qq44 qq12 qq28) => have qq324 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq39 3 qq12 47 rfl rfl) _ _
     (Tropic.spot_intro qq4 qq39 22 qq28 47 rfl rfl) qq296 qq323 (Tropic.Mag.twoMark qq4 qq9) :); have qq361 := (fun (qq329 : Tropic.Cmp qq4 qq44 qq18 qq38) => have qq355 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq4 qq39 5 qq18 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 36 qq38 47 rfl rfl) qq329 qq354 (Tropic.Mag.twoMark qq4 qq9) :); have qq356 := (Tropic.Mag.plus _ _ _ _ qq318 _ (Tropic.Mag.plus _ _ _ _ qq324 _ qq355) :);
     have qq357 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq96 _ qq316) _ qq356 :); have qq358 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq4 qq39 qq9 _ (@Tropic.Mag.plus qq4 qq39 qq9 _ qq77 _ qq76) _
     (@Tropic.Mag.plus qq4 qq39 qq9 _ (@Tropic.Mag.weak qq4 qq39 qq9 qq44 qq38 _ (Tropic.spot_intro qq4 qq39 36 qq38 47 rfl rfl) qq9 _ (Tropic.spot_intro qq4 qq39 35 qq9 47 rfl rfl) qq343 qq346 (Tropic.Mag.twoMark qq4 qq9)) _
     (@Tropic.Mag.weak qq4 qq39 qq9 qq44 qq23 _ (Tropic.spot_intro qq4 qq39 1 qq23 47 rfl rfl) qq22 _ (Tropic.spot_intro qq4 qq39 8 qq22 47 rfl rfl) (Classical.byContradiction qq259) (Tropic.Step.cmp_z qq4 qq9 qq23 qq10 qq1)
     (Tropic.Mag.twoMark qq4 qq9)))) _ qq357 :); have qq359 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq348 _ qq349) _ qq358 :); have qq360 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq39 0 qq10 47 rfl rfl) _ _
     (Tropic.spot_intro qq4 qq39 1 qq23 47 rfl rfl) qq1 qq11 _ qq359 (@Tropic.checked qq4 qq39 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ qq360 :) :); have qq362 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro qq4 qq39 36 qq38 47 rfl rfl) qq361 :); have qq363 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 36))) qq362 8 :); have qq368 := (fun (qq325 : ¬Tropic.Cmp qq4 qq44 qq18 qq31) =>
     have qq364 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq4 qq39 15 qq31 47 rfl rfl) qq325 :); have qq365 := (Tropic.Lin.plus _ _ _ _ _ qq363 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 15))) qq364 :);
     have qq366 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq18 _ qq328) _ qq365 :); (Tropic.Lin.finish qq4 qq39 false qq18 true (Tropic.Pack.spot (Nat.pow 47 5)) (Tropic.spot_intro qq4 qq39 5 qq18 47 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 36)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 0)) 1))) 4) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 39)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 0)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 47 15)) (Tropic.Pack.spot (Nat.pow 47 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 5)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 36))) 8) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 47 15))))) qq366 0 (@Tropic.checked qq4 qq39 _ 47 rfl rfl) qq354 :) :); have qq369 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq39 5 qq18 47 rfl rfl) _ _
     (Tropic.spot_intro qq4 qq39 15 qq31 47 rfl rfl) (Classical.byContradiction qq368) qq354 (Tropic.Mag.twoMark qq4 qq9) :); have qq380 := (fun (qq377 : Tropic.Good qq4 true false qq31) => have qq378 := (Tropic.Step.sign_zero _ _ qq377
     (@Iff.mp _ _ (@Tropic.Op.leSub qq4 qq18 _) (@And.right _ _ (@mult z f))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq368) qq354 qq378 :) :); have qq382 := (fun (qq370 : ¬Tropic.Cmp qq4 qq44 qq31 qq10) =>
     have qq372 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq4 qq39 0 qq10 47 rfl rfl) qq370 :); have qq373 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0))) qq372 3 :);
     have qq376 := (Tropic.Lin.plus _ _ _ _ _ qq373 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 40))) (Tropic.Lin.ofGood _ _ _ qq31 _ _ _ qq374 qq375) :); (Tropic.Lin.finish qq4 qq39 true qq31 false (Tropic.Pack.spot (Nat.pow 47 15))
     (Tropic.spot_intro qq4 qq39 15 qq31 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 40)) (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 47 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 39)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 0)) 4)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 15)) (Tropic.Pack.spot (Nat.pow 47 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 5)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 47 0))) 3) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 40))))) (Tropic.Lin.plus _ _ _ _ _ qq371 _ qq376) 0 (@Tropic.checked qq4 qq39 _ 47 rfl rfl) qq380 :) :); have qq383 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction qq368) qq354 :); have qq384 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq39 15 qq31 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 0 qq10 47 rfl rfl) (Classical.byContradiction qq382) qq383
     (Tropic.Mag.twoMark qq4 qq9) :); have qq385 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq318 _ qq324) _ (Tropic.Mag.plus _ _ _ _ qq369 _ qq384) :); have qq386 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ qq275 _ qq293) _ (Tropic.Mag.plus _ _ _ _ qq317 _ qq385) :); have qq387 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq39 0 qq10 47 rfl rfl) _ _
     (Tropic.spot_intro qq4 qq39 1 qq23 47 rfl rfl) qq1 qq11 _ qq386 (@Tropic.checked qq4 qq39 _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ qq387 :) :); have qq389 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro qq4 qq39 22 qq28 47 rfl rfl) qq388 :); have qq397 := (fun (qq392 : Tropic.Good qq4 true true qq12) => have qq393 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction qq174) qq392 :);
     have qq394 := (Tropic.Step.prod_right qq4 qq16 qq12 qq17 rfl qq393 :); have qq395 := (Tropic.Step.prod_left qq4 qq17 qq21 qq22 rfl qq394 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq259)
     (Tropic.Step.cmp_z qq4 qq9 qq23 qq10 qq1) qq395 :) :); have qq399 := (fun (qq294 : ¬Tropic.Cmp qq4 qq44 qq12 qq29) => have qq390 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro qq4 qq39 14 qq29 47 rfl rfl) qq294 :);
     have qq391 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 22))) qq389 (Tropic.Pack.spot (Nat.pow 47 14)) qq390 :); (Tropic.Lin.finish qq4 qq39 true qq12 true (Tropic.Pack.spot (Nat.pow 47 3))
     (Tropic.spot_intro qq4 qq39 3 qq12 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 14)) (Tropic.Pack.spot (Nat.pow 47 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 47 22))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 22))) (Tropic.Pack.spot (Nat.pow 47 14)))) (Tropic.Lin.plus _ _ _ _ _ qq295 _ qq391) 0 (@Tropic.checked qq4 qq39 _ 47 rfl rfl) qq397 :) :);
     have qq400 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq39 3 qq12 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 14 qq29 47 rfl rfl) (Classical.byContradiction qq399) qq323 (Tropic.Mag.twoMark qq4 qq9) :); have qq418 := (fun
     (qq416 : Tropic.Good qq4 true false qq29) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq399) qq323 (Tropic.Step.sign_zero _ _ qq416 qq134) :); have qq420 := (fun (qq409 : ¬Tropic.Cmp qq4 qq44 qq29 qq27) =>
     have qq413 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq4 qq39 13 qq27 47 rfl rfl) qq409 :); have qq415 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13))) qq413 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 47 21))) qq414 :); (Tropic.Lin.finish qq4 qq39 true qq29 false (Tropic.Pack.spot (Nat.pow 47 14)) (Tropic.spot_intro qq4 qq39 14 qq29 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 14)) (Tropic.Pack.spot (Nat.pow 47 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 21))
     (Tropic.Pack.spot (Nat.pow 47 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3))))) (Tropic.Pack.spot (Nat.pow 47 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 47 21))))) (Tropic.Lin.plus _ _ _ _ _ qq412 _ qq415) 0 (@Tropic.checked qq4 qq39 _ 47 rfl rfl) qq418 :) :); have qq421 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq399) qq323 :);
     have qq422 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq39 14 qq29 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 13 qq27 47 rfl rfl) (Classical.byContradiction qq420) qq421 (Tropic.Mag.twoMark qq4 qq9) :); have qq427 := (fun
     (qq402 : Tropic.Cmp qq4 qq44 qq18 qq38) => have qq423 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq4 qq39 qq9 _ qq400 _ (@Tropic.Mag.weak qq4 qq39 qq9 qq44 qq18 _ (Tropic.spot_intro qq4 qq39 5 qq18 47 rfl rfl) qq38 _
     (Tropic.spot_intro qq4 qq39 36 qq38 47 rfl rfl) qq402 qq354 (Tropic.Mag.twoMark qq4 qq9))) _ (Tropic.Mag.plus _ _ _ _ qq408 _ qq422) :); have qq424 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq4 qq39 qq9 _
     (@Tropic.Mag.plus qq4 qq39 qq9 _ qq76 _ (@Tropic.Mag.weak qq4 qq39 qq9 qq44 qq23 _ (Tropic.spot_intro qq4 qq39 1 qq23 47 rfl rfl) qq22 _ (Tropic.spot_intro qq4 qq39 8 qq22 47 rfl rfl) (Classical.byContradiction qq259)
     (Tropic.Step.cmp_z qq4 qq9 qq23 qq10 qq1) (Tropic.Mag.twoMark qq4 qq9))) _ (@Tropic.Mag.plus qq4 qq39 qq9 _ qq96 _ qq318)) _ qq423 :); have qq425 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq275 _ qq293) _ qq424 :);
     have qq426 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq39 0 qq10 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 1 qq23 47 rfl rfl) qq1 qq11 _ qq425 (@Tropic.checked qq4 qq39 _ 47 rfl rfl) :);
     (Tropic.Mag.finish _ _ qq426 :) :); have qq428 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq4 qq39 36 qq38 47 rfl rfl) qq427 :); have qq429 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 47 36))) qq428 8 :); have qq434 := (fun (qq401 : ¬Tropic.Cmp qq4 qq44 qq18 qq31) => have qq430 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq4 qq39 15 qq31 47 rfl rfl) qq401 :);
     have qq431 := (Tropic.Lin.plus _ _ _ _ _ qq429 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 15))) qq430 :); have qq432 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq18 _ qq328) _ qq431 :);
     (Tropic.Lin.finish qq4 qq39 false qq18 true (Tropic.Pack.spot (Nat.pow 47 5)) (Tropic.spot_intro qq4 qq39 5 qq18 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 47 36)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 0)) 1))) 4) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 39)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 0)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 15)) (Tropic.Pack.spot (Nat.pow 47 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 5))))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 36))) 8) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 15))))) qq432 0 (@Tropic.checked qq4 qq39 _ 47 rfl rfl) qq354 :) :);
     have qq435 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq39 5 qq18 47 rfl rfl) _ _ (Tropic.spot_intro qq4 qq39 15 qq31 47 rfl rfl) (Classical.byContradiction qq434) qq354 (Tropic.Mag.twoMark qq4 qq9) :); have qq443 := (fun
     (qq440 : Tropic.Good qq4 true false qq31) => have qq441 := (Tropic.Step.sign_zero _ _ qq440 (@Iff.mp _ _ (@Tropic.Op.leSub qq4 qq18 _) (@And.right _ _ (@mult z f))) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction qq434) qq354 qq441 :) :); have qq445 := (fun (qq436 : ¬Tropic.Cmp qq4 qq44 qq31 qq10) => have qq437 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq4 qq39 0 qq10 47 rfl rfl) qq436 :);
     have qq438 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0))) qq437 3 :); have qq439 := (Tropic.Lin.plus _ _ _ _ _ qq438 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 40)))
     (Tropic.Lin.ofGood _ _ _ qq31 _ _ _ qq374 qq375) :); (Tropic.Lin.finish qq4 qq39 true qq31 false (Tropic.Pack.spot (Nat.pow 47 15)) (Tropic.spot_intro qq4 qq39 15 qq31 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 40)) (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 47 39)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 47 0)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 15)) (Tropic.Pack.spot (Nat.pow 47 39))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 47 5)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0))) 3) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 40))))) (Tropic.Lin.plus _ _ _ _ _ qq371 _ qq439) 0
     (@Tropic.checked qq4 qq39 _ 47 rfl rfl) qq443 :) :); have qq446 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq434) qq354 :); have qq447 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq39 15 qq31 47 rfl rfl) _ _
     (Tropic.spot_intro qq4 qq39 0 qq10 47 rfl rfl) (Classical.byContradiction qq445) qq446 (Tropic.Mag.twoMark qq4 qq9) :); have qq448 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq400 _ qq435) _
     (Tropic.Mag.plus _ _ _ _ qq447 _ qq422) :); have qq449 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq4 qq39 qq9 _ (@Tropic.Mag.plus qq4 qq39 qq9 _ qq76 _ (@Tropic.Mag.weak qq4 qq39 qq9 qq44 qq23 _
     (Tropic.spot_intro qq4 qq39 1 qq23 47 rfl rfl) qq22 _ (Tropic.spot_intro qq4 qq39 8 qq22 47 rfl rfl) (Classical.byContradiction qq259) (Tropic.Step.cmp_z qq4 qq9 qq23 qq10 qq1) (Tropic.Mag.twoMark qq4 qq9))) _
     (@Tropic.Mag.plus qq4 qq39 qq9 _ qq96 _ (@Tropic.Mag.weak qq4 qq39 qq9 qq44 qq20 _ (Tropic.spot_intro qq4 qq39 6 qq20 47 rfl rfl) _ _ qq276 (Classical.byContradiction qq290) qq288 (Tropic.Mag.twoMark qq4 qq9)))) _ qq448 :);
     have qq450 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq275 _ qq293) _ qq449 :); have qq452 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq39 0 qq10 47 rfl rfl) _ _
     (Tropic.spot_intro qq4 qq39 1 qq23 47 rfl rfl) qq1 qq11 _ qq450 qq451 :); (Tropic.Mag.finish _ _ qq452 :)
   exact Classical.byContradiction qq453)

variable [z.OffBook]

lemma Fit.entry (h : f.Fit) : f.entry / z.n =ₐ[Ceiling.v] f.earn := by
  have e : f.entry = f.vsum + f.vo - z.tax f.s z.k.dg -
      2 * (z.k.dg * hexp (-z.fader)) := by
    rw [mul_left_comm (2:ℝˢ)]
    (suffices q0 : ∀ (P : Production) {f : Flyer P.toScenery}, Flyer.entry f = ∑ j, Flyer.u f j + Flyer.v f - (Nat.cast (Stamp.m f.s P.dial.n) * Band.ell f.s.toBand + Nat.cast (Module.finrank ℚ P.K) * Nat.cast
       (Stamp.m f.s P.dial.n) * Real.exp (-Nat.cast (Scenery.N P.toScenery))) - Nat.cast (Module.finrank ℚ P.K) * (Nat.cast 2 * Real.exp (-Nat.cast (Scenery.N P.toScenery))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q15 := fixed ℝ
        have q23 := fun (q9 : ShelfModel.Stage) => have q21 := (fun (q10 : ShelfModel.Sample → Production) (q11 : Rep q9 z.p q10) => have q19 := (fun (q12 : Reidx q9) (q13 : (i : ShelfModel.Sample) → Flyer (q10 (q12.run i)).toScenery)
          (q14 : Rep q12.stage f q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q10 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q11 q12) :);
          have q17 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ q13 q16 q14 :); have q18 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Flyer.entry ρ.2) _ q15 _ q17
          (@Transfer.tr_std q12.stage Type ℝ) :); (Transfer.doneBase q12.stage _ q18 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType q9 _ _ _ _ (@Transfer.Prog.models_push q9 (PUnit.{1}) _ _ _ z.p _ q10
          (@Transfer.Prog.models_empty q9) q11)) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 (Type 2) Production) q21 :)
        let q27 := vsum f + vo f
        let q28 := NF.dg (Playhouse.k z)
        let q29 := Playhouse.tax z (s f) q28
        let q30 := q27 - q29
        have q31 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q32 := hexp (-Playhouse.fader z)
        let q33 := 2 * q32
        let q34 := q28 * q33
        have q35 := @instAddHy._proof_1 ℝ Real.instAdd (vsum f) (vo f)
        let q41 : (Hy ℝ) := hnatCast (Slot.m (s f) (Playhouse.n z))
        let q42 := q41 * Slot.ell (s f)
        let q43 := q28 * q41
        let q44 := q43 * q32
        have q45 := @instMulHy._proof_1 ℝ Real.instMul q41 (Slot.ell (s f))
        have q46 := @hnatCast._proof_1 ℝ Real.instNatCast (Slot.m (s f) (Playhouse.n z))
        have q69 := @instNegHy._proof_1 ℝ Real.instNeg (Playhouse.fader z)
        have q81 := @instMulHy._proof_1 ℝ Real.commRing.toMonoidWithZero.toMulOneClass.toMul q28 q33
        have q82 := @instMulHy._proof_1 ℝ Real.commRing.toMonoidWithZero.toMulOneClass.toMul 2 q32
        have q97 := fun (q1 : ShelfModel.Stage) => have q95 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q93 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q91 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Flyer (q2 (q4.run (q6.run i))).toScenery) (q8 : Rep q6.stage f q7) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _
          (fun i => q2 (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ q7 q24 q8 :);
          have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q23) _ q25 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@vsum._proof_1 z f) _ q25 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _
          (vsum f) _ (fun i => ∑ j, Flyer.u (q7 i) j) (@Transfer.Prog.models_empty q6.stage) q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@vo._proof_1 z f) _ q25 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _
          (vo f) _ (fun i => Flyer.v (q7 i)) q37 q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ q27 _ (fun i => ∑ j, Flyer.u (q7 i) j + Flyer.v (q7 i)) (@Transfer.Prog.models_empty q6.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q35 _ q39) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@s._proof_1 z f) _ q25 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (s f) _ (fun i => (q7 i).s)
          (@Transfer.Prog.models_empty q6.stage) q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx
          (Rep.reidx q3 q4) q6) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q4.run
          (q6.run i))).toScenery) (@Transfer.Prog.models_empty q6.stage) q50 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 (sceneOf z.p)) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (Playhouse.n z) _ (fun i => (q2 (q4.run (q6.run i))).dial.n) q48 q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1 (s f) (Playhouse.n z)) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ (Slot.m (s f) (Playhouse.n z)) _ (fun i => Stamp.m (q7 i).s (q2 (q4.run (q6.run i))).dial.n) (@Transfer.Prog.models_empty q6.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ q41 _ (fun i =>
          Nat.cast (Stamp.m (q7 i).s (q2 (q4.run (q6.run i))).dial.n)) (@Transfer.Prog.models_empty q6.stage) (Transfer.Prog.rep_read _ _ _ _ _ q46 _ q55) :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 (s f)) _ q48 :);
          have q58 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I (s f)) _ (fun i => (q7 i).s.toBand) (@Transfer.Prog.models_empty q6.stage) q57 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1
          (Slot.I (s f))) _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ (Slot.ell (s f)) _ (fun i => Band.ell (q7 i).s.toBand) q56 q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ q42 _ (fun i =>
          Nat.cast (Stamp.m (q7 i).s (q2 (q4.run (q6.run i))).dial.n) * Band.ell (q7 i).s.toBand) (@Transfer.Prog.models_empty q6.stage) (Transfer.Prog.rep_read _ _ _ _ _ q45 _ q60) :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _
          (snapshot._proof_1 (sceneOf z.p)) _ q51 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ (Playhouse.k z) _ (fun i => (q2 (q4.run (q6.run i))).toStationField)
          (@Transfer.Prog.models_empty q6.stage) q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 (Playhouse.k z)) _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ q28 _ (fun i => Nat.cast
          (Module.finrank ℚ (q2 (q4.run (q6.run i))).K)) (@Transfer.Prog.models_empty q6.stage) q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ q41 _ (fun i => Nat.cast (Stamp.m (q7 i).s (q2 (q4.run
          (q6.run i))).dial.n)) q65 (Transfer.Prog.rep_read _ _ _ _ _ q46 _ q55) :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q28 q41) _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q15 _ q43 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q4.run (q6.run i))).K) * Nat.cast (Stamp.m (q7 i).s (q2 (q4.run (q6.run i))).dial.n)) (@Transfer.Prog.models_empty q6.stage) q67 :);
          have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.fader._proof_1 z) _ q24 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ (Playhouse.fader z) _ (fun i => Nat.cast (Scenery.N (q2 (q4.run
          (q6.run i))).toScenery)) (@Transfer.Prog.models_empty q6.stage) q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ (-Playhouse.fader z) _ (fun i => -Nat.cast (Scenery.N (q2 (q4.run (q6.run i))).toScenery))
          (@Transfer.Prog.models_empty q6.stage) (Transfer.Prog.rep_read _ _ _ _ _ q69 _ q71) :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 (-Playhouse.fader z)) _ q72 :); have q74 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q15 _ q32 _ (fun i => Real.exp (-Nat.cast (Scenery.N (q2 (q4.run (q6.run i))).toScenery))) q68 q73 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q43 q32) _ q74 :);
          have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ q44 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q4.run (q6.run i))).K) * Nat.cast (Stamp.m (q7 i).s (q2 (q4.run (q6.run i))).dial.n) * Real.exp (-Nat.cast (Scenery.N (q2
          (q4.run (q6.run i))).toScenery))) q61 q75 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q42 q44) _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ q29 _ (fun i =>
          Nat.cast (Stamp.m (q7 i).s (q2 (q4.run (q6.run i))).dial.n) * Band.ell (q7 i).s.toBand + Nat.cast (Module.finrank ℚ (q2 (q4.run (q6.run i))).K) * Nat.cast (Stamp.m (q7 i).s (q2 (q4.run (q6.run i))).dial.n) * Real.exp (-Nat.cast
          (Scenery.N (q2 (q4.run (q6.run i))).toScenery))) q40 q77 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q27 q29) _ q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ q30 _
          (fun i => ∑ j, Flyer.u (q7 i) j + Flyer.v (q7 i) - (Nat.cast (Stamp.m (q7 i).s (q2 (q4.run (q6.run i))).dial.n) * Band.ell (q7 i).s.toBand + Nat.cast (Module.finrank ℚ (q2 (q4.run (q6.run i))).K) * Nat.cast (Stamp.m (q7 i).s (q2
          (q4.run (q6.run i))).dial.n) * Real.exp (-Nat.cast (Scenery.N (q2 (q4.run (q6.run i))).toScenery)))) (@Transfer.Prog.models_empty q6.stage) q79 :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _ q82 _
          (@Transfer.Prog.models_push _ _ _ q15 _ q32 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q15 _ _ _ _ (@Transfer.Prog.models_empty q6.stage) (@Transfer.tr_std _ ℝ _)) q73) :); have q84 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q15 _ q33 _ (fun i => Nat.cast 2 * Real.exp (-Nat.cast (Scenery.N (q2 (q4.run (q6.run i))).toScenery))) q65 q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ q34 _ (fun i => Nat.cast (Module.finrank ℚ (q2
          (q4.run (q6.run i))).K) * (Nat.cast 2 * Real.exp (-Nat.cast (Scenery.N (q2 (q4.run (q6.run i))).toScenery)))) q80 (Transfer.Prog.rep_read _ _ _ _ _ q81 _ q84) :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instSubHy._proof_1 ℝ Real.instSub q30 q34) _ q85 :); have q87 := (Transfer.tr_eq _ _ (Advert.entry f) _ _ _ q26 q86 :); have q89 := (fun (q88 : ShelfModel.Sample) => @q0 (q2 (q4.run (q6.run q88))) (q7 q88) :);
          (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q87 q89) :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.p q2 q3 q4))) q91 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q93 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q95 :)
        exact Transfer.doneClose _ _ q97); clear f entry h; intro P f); rfl
  rw [e,sub_div,sub_div,add_div]
  have a := z.tax_value f.s h.normal.1 (D := z.k.dg) (by (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 := NF.dg (Playhouse.k z)
                                                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                          let q5 := Tropic.Op.neg q4 q2
                                                          let q6 := Tropic.Op.sub q4 |q2| q2
                                                          let q7 := Tropic.Step.one q4
                                                          have q8 := Tropic.spot_intro q4 ({ base := 23, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.zero q4)
                                                                                               fun h => q6)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => |q2|) fun h => Tropic.Op.sub q4 |q2| q5) (Tropic.fork q4 6 (fun h =>
                                                            Tropic.Op.sub q4 q7 q2) fun h => q7)) }) 0 q5 23 rfl rfl
                                                          have q9 := Tropic.spot_intro q4 ({ base := 23, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.zero q4)
                                                                                               fun h => q6)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => |q2|) fun h => Tropic.Op.sub q4 |q2| q5) (Tropic.fork q4 6 (fun h =>
                                                            Tropic.Op.sub q4 q7 q2) fun h => q7)) }) 1 q2 23 rfl rfl
                                                          have q10 := Tropic.spot_intro q4 ({ base := 23, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h =>
                                                                                                Tropic.Step.zero q4) fun h => q6)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => |q2|) fun h => Tropic.Op.sub q4 |q2| q5) (Tropic.fork q4 6
                                                            (fun h => Tropic.Op.sub q4 q7 q2) fun h => q7)) }) 2 (Tropic.Step.zero q4) 23 rfl rfl
                                                          have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Op.negRow q4 q2)
                                                          have q12 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ q6 _ (@Tropic.spot_intro q4 _ 3 q6 23 rfl rfl) q2 _ q9 _ _ (@Tropic.spot_intro q4 _ 4 _ 23 rfl rfl)
                                                            (@Tropic.Op.subRow q4 _ q2))
                                                          have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ q12
                                                          have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 23 rfl rfl) q5 _ q8 _ _ (@Tropic.spot_intro q4 _ 4 _ 23 rfl rfl)
                                                            (@Tropic.Op.subRow q4 _ q5)) _ (@Tropic.Lin.rzTimes q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 6 _ 23 rfl rfl) q2 _ q9 q7 _
                                                            (@Tropic.spot_intro q4 _ 7 q7 23 rfl rfl) (@Tropic.Op.subRow q4 q7 q2)) 2)
                                                          have q15 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
                                                          have q16 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
                                                          have q17 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ q10 (Tropic.Step.of_zero _ _ true q16)
                                                          have q18 := Tropic.Lin.plus _ _ _ _ _ q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q17
                                                          have q22 := Tropic.spot_intro q4 ({ base := 23, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h =>
                                                                                                Tropic.Step.zero q4) fun h => q6)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => |q2|) fun h => Tropic.Op.sub q4 |q2| q5) (Tropic.fork q4 6
                                                            (fun h => Tropic.Op.sub q4 q7 q2) fun h => q7)) }) 3 q6 23 rfl rfl
                                                          have q28 := Tropic.spot_intro q4 ({ base := 23, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h =>
                                                                                                Tropic.Step.zero q4) fun h => q6)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => |q2|) fun h => Tropic.Op.sub q4 |q2| q5) (Tropic.fork q4 6
                                                            (fun h => Tropic.Op.sub q4 q7 q2) fun h => q7)) }) 5 (Tropic.Op.sub q4 |q2| q5) 23 rfl rfl
                                                          have q29 := Tropic.spot_intro q4 ({ base := 23, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h =>
                                                                                                Tropic.Step.zero q4) fun h => q6)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => |q2|) fun h => Tropic.Op.sub q4 |q2| q5) (Tropic.fork q4 6
                                                            (fun h => Tropic.Op.sub q4 q7 q2) fun h => q7)) }) 6 (Tropic.Op.sub q4 q7 q2) 23 rfl rfl
                                                          have q30 := @Iff.mp (1 ≤ q2) (Tropic.Good q4 true true (Tropic.Op.sub q4 q7 q2)) (Tropic.Op.leSub q4 q7 q2) (NF.dg_ge (Playhouse.k z))
                                                          have q31 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q29 q30) 2
                                                          have q35 := fun (q1 : ¬|q2| ≤ q2) => have q21 := (fun (q19 : ¬Tropic.Good q4 true false q6) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q2) (@Tropic.Step.sign_cover q4 q6 q19)) :);
                                                            have q23 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q22 (Classical.byContradiction q21) :); have q26 := (fun (q24 : Tropic.Good q4 false false q6) => have q25 := (@Iff.mpr _
                                                            (Tropic.Good q4 true true q6) (Tropic.Op.leSub q4 (|q2|) q2) (Tropic.Step.of_zero _ _ true q24) :); (q1 q25 :) :); have q27 := (Tropic.Step.of_zero _
                                                            (Tropic.Op.sub q4 |q2| q5) true (Tropic.Op.maxComp q4 q2 q5 q26) :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))
                                                            (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q28 q27) _ q31 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) q23 _ q32 :);
                                                            (Tropic.Lin.finish q4 ({ base := 23, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.zero q4)
                                                                                       fun h => q6)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => |q2|) fun h => Tropic.Op.sub q4 |q2| q5) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q7 q2)
                                                               fun h => q7)) }) true q7 true (Tropic.Pack.spot (Nat.pow 23 7)) (@Tropic.spot_intro _ _ 7 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))
                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 23 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 23 7)))) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.plus
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q33) 1
                                                               (@Tropic.checked q4 _ _ 23 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                          exact Classical.byContradiction q35))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Scale.v Ceiling
   let q3 : (Hy ℝ) := hnatCast (Playhouse.n z)
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 := NF.dg (Playhouse.k z) * hexp (-Playhouse.fader z)
   let q6 := 2 * q5
   let q7 := q6 / q3
   let q8 := vsum f / q3 + vo f / q3 - Playhouse.tax z (s f) (NF.dg (Playhouse.k z)) / q3 - q7
   have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q11 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q10 }
   let q12 := Tropic.Step.two q11
   let q13 := q8 - earn f
   let q14 := Tropic.Step.one q11
   let q15 : (Tropic.Basis q11) := { base := 33, env := Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => vo f / q3 - y f) fun h => q14) (Tropic.fork q11 2 (fun h => q13) (Tropic.fork q11 3 (fun h =>
                                       vsum f / q3) fun h => vo f / q3))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => vsum f / q3 + vo f / q3) (Tropic.fork q11 6 (fun h => vsum f / q3 + vo f / q3 - Playhouse.tax z (s f) (NF.dg
                                       (Playhouse.k z)) / q3) fun h => Playhouse.tax z (s f) (NF.dg (Playhouse.k z)) / q3)) (Tropic.fork q11 8 (fun h => q8) (Tropic.fork q11 9 (fun h => q7) fun h => Advert.total f)))) (Tropic.fork q11 16
     (Tropic.fork q11 13 (Tropic.fork q11 11 (fun h => y f) (Tropic.fork q11 12 (fun h => Advert.total f + y f) fun h => Advert.total f + y f - Slot.mu (s f))) (Tropic.fork q11 14 (fun h => Slot.t (s f) * Slot.ell (s f)) (Tropic.fork q11 15
     (fun h => Playhouse.tax z (s f) (NF.dg (Playhouse.k z)) / q3 - Slot.mu (s f)) fun h => vsum f / q3 - Advert.total f))) (Tropic.fork q11 19 (Tropic.fork q11 17 (fun h => q6) (Tropic.fork q11 18 (fun h => q5) fun h => q3))
     (Tropic.fork q11 20 (fun h => Tropic.Op.inv q11 q3) (Tropic.fork q11 21 (fun h => hnatCast (Playhouse.high z).T) fun h => hnatCast (Playhouse.high z).T ^ 4)))) }
   have q16 := Tropic.spot_intro q11 q15 3 (vsum f / q3) 33 rfl rfl
   have q17 := Tropic.spot_intro q11 q15 4 (vo f / q3) 33 rfl rfl
   have q18 := Tropic.spot_intro q11 q15 5 (vsum f / q3 + vo f / q3) 33 rfl rfl
   have q19 := @Eq.refl (Obj.El (fixed ℝ)) (vsum f / q3 + vo f / q3)
   have q20 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q18 q19)
   have q21 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q11 q15 6 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q11 q15 7 _ 33 rfl rfl) _ _ q18 (@Tropic.Op.subRow q11 _ _)
   have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21) _ (@Tropic.Lin.rzPlus q11 q15 _ (@Tropic.Lin.radd q11 q15 q8 _ (@Tropic.spot_intro q11 q15 8 q8 33 rfl rfl) q7 _ (@Tropic.spot_intro q11 q15 9 q7 33 rfl rfl) _ _
     (@Tropic.spot_intro q11 q15 6 _ 33 rfl rfl) (@Tropic.Op.subRow q11 _ q7)) _ (@Tropic.Lin.radd q11 q15 _ _ (@Tropic.spot_intro q11 q15 10 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q11 q15 11 _ 33 rfl rfl) _ _
     (@Tropic.spot_intro q11 q15 12 _ 33 rfl rfl) rfl))
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q15 _ (@Tropic.Lin.radd q11 q15 _ _ (@Tropic.spot_intro q11 q15 13 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q11 q15 14 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q11 q15 12 _ 33 rfl rfl)
     (@Tropic.Op.subRow q11 _ _))) _ (@Tropic.Lin.radd q11 q15 q13 _ (@Tropic.spot_intro q11 q15 2 q13 33 rfl rfl) _ _ (@Tropic.spot_intro q11 q15 13 _ 33 rfl rfl) q8 _ (@Tropic.spot_intro q11 q15 8 q8 33 rfl rfl)
     (@Tropic.Op.subRow q11 q8 _))
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q15 _ (@Tropic.Lin.radd q11 q15 _ _ (@Tropic.spot_intro q11 q15 16 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q11 q15 10 _ 33 rfl rfl) _ _ q16 (@Tropic.Op.subRow q11 _ _))) _
     (@Tropic.Lin.rzNeg q11 q15 _ (@Tropic.Lin.radd q11 q15 _ _ (@Tropic.spot_intro q11 q15 0 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q11 q15 11 _ 33 rfl rfl) _ _ q17 (@Tropic.Op.subRow q11 _ _)))
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q15 _ _ (@Tropic.spot_intro q11 q15 15 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q11 q15 14 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q11 q15 7 _ 33 rfl rfl)
     (@Tropic.Op.subRow q11 _ _)) _ q24
   have q26 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25)
   have q29 := Tropic.Op.scaleMul q11 2 q5 q6 1 2 rfl (Tropic.Op.castRow q11 2)
   have q30 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q11 q15 17 q6 33 rfl rfl) _ _ (Tropic.spot_intro q11 q15 18 q5 33 rfl rfl) _ _ q29
   have q31 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzNeg _ _ _ q30)
   have q37 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v (Playhouse.high z).r) (Scale.v (Playhouse.high z).h) q14) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
   have q38 := Tropic.Step.cmp_link q11 (Q 400000000) (Scale.v (Playhouse.high z).h) q14 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q37)
   have q45 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q15 1 q14 33 rfl rfl)
   have q46 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q2 _ q45) 4
   have q47 := @Iff.mp _ (¬Tropic.Cmp q11 q2 q3 (hnatCast (Playhouse.high z).T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds _))
   have q48 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q11 q15 19 q3 33 rfl rfl) _ _ (@Tropic.spot_intro q11 q15 20 _ 33 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q47)
   have q49 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q48)
   have q53 := Tropic.spot_intro q11 q15 21 (hnatCast (Playhouse.high z).T) 33 rfl rfl
   have q54 := @Iff.mp _ (¬Tropic.Cmp q11 q2 (hnatCast (Playhouse.high z).T) q14) (@Iff.refl _) (@And.left _ _ (@Settings.bounds _))
   have q55 := Tropic.Mag.ofPow _ _ _ _ q53 _ _ (@Tropic.spot_intro q11 q15 22 _ 33 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q54)
   have q56 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q55)
   have q59 := fun (q57 : (Tropic.Good q11 false false (hnatCast (Playhouse.high z).T ^ 4) :)) => Tropic.Step.cmp_z _ _ _ _ q54 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q11 _ _ 3 rfl) q57)
   have q60 := Tropic.Mag.strong _ _ q2 _ _ _ (@Tropic.spot_intro q11 q15 22 _ 33 rfl rfl) _ _ (Tropic.spot_intro q11 q15 19 q3 33 rfl rfl) q47 q59
   have q82 := fun (q1 : ¬AlmostEq q2 q8 (earn f)) => have q36 := (fun (q35 : ¬Tropic.Cmp q11 q2 q14 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q35) :); have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q38 :);
     have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q15 1 q14 33 rfl rfl) _ _ (Tropic.spot_intro q11 q15 2 q13 33 rfl rfl) (Classical.byContradiction q36) q38 (Tropic.Mag.rootMark q11 q2) :); have q64 := (fun
     (q27 : Tropic.Cmp q11 q12 q13 q7) => have q41 := (fun (q34 : Tropic.Good q11 false false q6) => Tropic.Step.cmp_link _ _ _ _ q27 q39 (@Tropic.Step.prod_left q11 q6 _ q7 (@Tropic.Op.divRow q11 q6 q3) q34) :); have q43 := (fun
     (q28 : ¬Tropic.Cmp q11 q12 q6 q5) => have q32 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q11 q15 18 q5 33 rfl rfl) q28 :); have q33 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 18))) q32 2 :); (Tropic.Lin.finish q11 q15 false q6 true (Tropic.Pack.spot (Nat.pow 33 17)) (Tropic.spot_intro q11 q15 17 q6 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 33 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 18)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 18))) 2)) (Tropic.Lin.plus _ _ _ _ _ q31 _ q33) 0
     (@Tropic.checked q11 q15 _ 33 rfl rfl) q41 :) :); have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q41 :); have q51 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q15 q2 _ (@Tropic.Mag.ofMul q11 q15 q6 _
     (Tropic.spot_intro q11 q15 17 q6 33 rfl rfl) _ _ (@Tropic.spot_intro q11 q15 20 _ 33 rfl rfl) q7 _ (Tropic.spot_intro q11 q15 9 q7 33 rfl rfl) (@Tropic.Op.divRow q11 q6 q3) (@Tropic.Step.cmp_link q11 q12 q13 q7 q27 q39))) _ q50 :);
     have q52 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q46 _ q49) _ q51 :); have q61 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q11 q15 q2 _ (@Tropic.Mag.strong q11 q15 q2 q2 q14 _
     (Tropic.spot_intro q11 q15 1 q14 33 rfl rfl) _ _ q53 q54 q38) 4) _ (@Tropic.Mag.plus q11 q15 q2 _ (@Tropic.Mag.weak q11 q15 q2 q12 q13 _ (Tropic.spot_intro q11 q15 2 q13 33 rfl rfl) q7 _
     (Tropic.spot_intro q11 q15 9 q7 33 rfl rfl) q27 q39 (@Tropic.Mag.twoMark q11 q2)) _ (@Tropic.Mag.weak q11 q15 q2 q12 q6 _ (Tropic.spot_intro q11 q15 17 q6 33 rfl rfl) q5 _ (Tropic.spot_intro q11 q15 18 q5 33 rfl rfl)
     (Classical.byContradiction q43) q41 (@Tropic.Mag.twoMark q11 q2))) :); have q62 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q56 _ q60) _ q61 :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q11 q15 18 q5 33 rfl rfl) _ _ (Tropic.spot_intro q11 q15 1 q14 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Playhouse.glitter_decay z qi1)) q44 _ (Tropic.Mag.plus _ _ _ _ q52 _ q62)
     (@Tropic.checked q11 q15 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :) :); have q65 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q11 q15 9 q7 33 rfl rfl) q64 :); have q66 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ false q13 _ q26) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) q65 :); have q69 := (fun (q67 : Tropic.Cmp q11 q12 q13 (Playhouse.tax z (s f) (NF.dg (Playhouse.k z)) / q3 - Slot.mu (s f))) =>
     have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q11 q15 15 _ 33 rfl rfl) _ _ (Tropic.spot_intro q11 q15 1 q14 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) a) (@Tropic.Step.cmp_link q11 q12 q13 _ q67 q39) _
     (@Tropic.Mag.plus q11 q15 q2 _ q50 _ (@Tropic.Mag.weak q11 q15 q2 q12 q13 _ (Tropic.spot_intro q11 q15 2 q13 33 rfl rfl) _ _ (@Tropic.spot_intro q11 q15 15 _ 33 rfl rfl) q67 q39 (@Tropic.Mag.twoMark q11 q2)))
     (@Tropic.checked q11 q15 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :) :); have q70 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (@Tropic.spot_intro q11 q15 15 _ 33 rfl rfl) q69 :); have q73 := (fun (q71 : Tropic.Cmp q11 q12 q13
     (vsum f / q3 - Advert.total f)) => have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q11 q15 16 _ 33 rfl rfl) _ _ (Tropic.spot_intro q11 q15 1 q14 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@units z f qi1)))
     (@Tropic.Step.cmp_link q11 q12 q13 _ q71 q39) _ (@Tropic.Mag.plus q11 q15 q2 _ q50 _ (@Tropic.Mag.weak q11 q15 q2 q12 q13 _ (Tropic.spot_intro q11 q15 2 q13 33 rfl rfl) _ _ (@Tropic.spot_intro q11 q15 16 _ 33 rfl rfl) q71 q39
     (@Tropic.Mag.twoMark q11 q2))) (@Tropic.checked q11 q15 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q72 :) :); have q74 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q11 q15 16 _ 33 rfl rfl) q73 :); have q79 := (fun
     (q9 : ¬Tropic.Cmp q11 q12 q13 (vo f / q3 - y f)) => have q75 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q11 q15 0 _ 33 rfl rfl) q9 :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 16)) q74
     (Tropic.Pack.spot (Nat.pow 33 0)) q75 :); have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15))) q70 _ q76 :); (Tropic.Lin.finish q11 q15 false q13 false (Tropic.Pack.spot (Nat.pow 33 2))
     (@Tropic.spot_intro q11 _ 2 q13 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3))
     (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.spot (Nat.pow 33 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 13)) (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.Pack.spot (Nat.pow 33 0))))) (Tropic.Lin.plus _ _ _ _ _ q66 _ q77) 0 (@Tropic.checked q11 q15 _ 33 rfl rfl) q39 :) :);
     have q80 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q79) q39 :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 33 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) (@And.right _ _ (@units z f qi1))) q80 _ (@Tropic.Mag.plus q11 q15 q2 _ q50 _ (@Tropic.Mag.weak q11 q15 q2 q12 q13 _ (Tropic.spot_intro q11 q15 2 q13 33 rfl rfl) _ _ (@Tropic.spot_intro q11 q15 0 _ 33 rfl rfl)
     (Classical.byContradiction q79) q39 (@Tropic.Mag.twoMark q11 q2))) (@Tropic.checked q11 q15 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q81 :)
   exact Classical.byContradiction q82)

set_option maxHeartbeats 4000000 in
lemma Fit.due (h : f.Fit) {t} (q : Ceiling.Mod t) :
    f.due t / (z.n : ℝˢ)^2 =ₐ[Ceiling.v] f.fare t := by
  let w := z.high.overhead + (z.n*t + 2*z.high.overhead + hlog (hcard z.Pod+1 : ℝˢ)
    + z.fader + 10)
  have e : f.due t = z.due f.s w (f.factor * (z.k.rd / 2)) := by
    unfold w; (suffices qqq0 : ∀ (P : Production), ∀ {x9 : Flyer P.toScenery}, ∀ {x10 : ℝ}, @Eq ℝ (Flyer.due x9 x10) (@HMul.hMul ℝ ℝ ℝ _ (Nat.cast (Stamp.m x9.s P.dial.n) * (x9.s.a⁻¹ - x9.s.b⁻¹)) (@HAdd.hAdd ℝ ℝ ℝ _ (@HAdd.hAdd ℝ ℝ ℝ _
                 (@HAdd.hAdd ℝ ℝ ℝ _ (@Kit.surcharge P.K _ (Params.overhead._proof_2 ⟨⟨PUnit.unit, P.toStationField⟩, P.kit⟩) P.kit) (@HAdd.hAdd ℝ ℝ ℝ _ (@HAdd.hAdd ℝ ℝ ℝ _ (@HAdd.hAdd ℝ ℝ ℝ _ (@HAdd.hAdd ℝ ℝ ℝ _ (Nat.cast P.dial.n * x10)
                 (@HMul.hMul ℝ ℝ ℝ _ (Nat.cast (nat_lit 2)) (@Kit.surcharge P.K _ (Params.overhead._proof_2 ⟨⟨PUnit.unit, P.toStationField⟩, P.kit⟩) P.kit))) (Real.log (Nat.cast (Nat.card (Scenery.Pad P.toScenery)) + 1))) (Nat.cast
                 (Scenery.N P.toScenery))) (Nat.cast (nat_lit 10)))) (@HMul.hMul ℝ ℝ ℝ _ (Nat.cast (Stamp.m x9.s P.dial.n)) (@HAdd.hAdd ℝ ℝ ℝ _ (@HMul.hMul ℝ ℝ ℝ _ (Sharp.discFactor (Stamp.m x9.s (Scenery.n P.toScenery)))
                 (@HDiv.hDiv ℝ ℝ ℝ _ (@rdLog P.K _ (NF.kits._proof_1 ⟨PUnit.unit, P.toStationField⟩)) (Nat.cast (nat_lit 2)))) (Scenery.coeff P.toScenery * Real.log (Nat.cast (nat_lit 2) / Band.ell x9.s.toBand)))))
                 (Scenery.coeff P.toScenery * Nat.cast (Scenery.N P.toScenery) ^ 6 / Band.ell x9.s.toBand))) from (by
                  set_option backward.isDefEq.respectTransparency false in
                  let qq12 := fixed ℝ
                  have qq31 := fun (qq13 : ShelfModel.Stage) => have qq29 := (fun (qq14 : ShelfModel.Sample → Production) (qq15 : Rep qq13 z.p qq14) => have qq27 := (fun (qq16 : Reidx qq13) (qq17 : (i : ShelfModel.Sample) → Flyer (qq14
                    (qq16.run i)).toScenery) (qq18 : Rep qq16.stage f qq17) => have qq21 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => qq14 (qq16.run i)) (@Transfer.Prog.models_empty qq16.stage)
                    (Rep.reidx qq15 qq16) :); have qq22 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ qq17 qq21 qq18 :); have qq25 := (fun (qq19 : ShelfModel.Sample → ℝ)
                    (qq20 : Rep qq16.stage t qq19) => have qq23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ t _ qq19 qq22 qq20 :); have qq24 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Flyer.due ρ.1.2 ρ.2) _ qq12 _ qq23
                    (@Transfer.tr_std qq16.stage Type ℝ) :); (Transfer.doneBase qq16.stage _ qq24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq16.stage Type ℝ) qq25 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _
                    (@Transfer.Prog.rep_readType qq13 _ _ _ _ (@Transfer.Prog.models_push qq13 (PUnit.{1}) _ _ _ z.p _ qq14 (@Transfer.Prog.models_empty qq13) qq15)) qq27 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq13 (Type 2) Production) qq29 :)
                  let qq36 := Playhouse.n z
                  let qq37 : (Hy ℝ) := hnatCast (Slot.m (s f) qq36)
                  let qq38 := qq37 * Playhouse.amp (s f)
                  let qq39 := Params.overhead (Playhouse.high z)
                  let qq40 := hnatCast qq36 * t
                  have qq41 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  let qq42 := 2 * qq39
                  let qq43 := qq40 + qq42
                  let qq44 : (Hy ℝ) := hnatCast (hcard (Playhouse.Pod z))
                  let qq45 := qq44 + 1
                  let qq46 := hlog qq45
                  let qq47 := qq43 + qq46
                  let qq48 := qq47 + Playhouse.fader z
                  have qq49 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                  let qq50 := qq48 + 10
                  let qq51 := qq39 + qq50
                  let qq52 := NF.rd (Playhouse.k z) / 2
                  let qq53 := factor f * qq52
                  let qq54 := Playhouse.coeff z * Playhouse.trouble (s f)
                  let qq55 := qq53 + qq54
                  let qq56 := qq37 * qq55
                  let qq57 := qq51 + qq56
                  let qq58 := Playhouse.fader z ^ 6
                  let qq59 := Playhouse.coeff z * qq58
                  let qq60 := Slot.ell (s f)
                  let qq61 := qq59 / qq60
                  let qq62 := qq57 + qq61
                  have qq63 := @instMulHy._proof_1 ℝ Real.instMul qq37 (Playhouse.amp (s f))
                  have qq64 := @hnatCast._proof_1 ℝ Real.instNatCast (Slot.m (s f) qq36)
                  let qq67 := sceneOf z.p
                  have qq76 := @instSubHy._proof_1 ℝ Real.instSub ((Slot.a (s f))⁻¹) ((Slot.b (s f))⁻¹)
                  have qq77 := @instInvHy._proof_1 ℝ Real.instInv (Slot.a (s f))
                  have qq83 := @instInvHy._proof_1 ℝ Real.instInv (Slot.b (s f))
                  have qq95 := @instAddHy._proof_1 ℝ Real.instAdd qq47 (Playhouse.fader z)
                  have qq96 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast qq36) t
                  have qq105 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (Playhouse.Pod z))
                  have qq124 := @instMulHy._proof_1 ℝ Real.instMul (factor f) qq52
                  have qq138 := fun (qq125 : ShelfModel.Stage) => have qq136 := (fun (qq126 : ShelfModel.Sample → Production) (qq127 : Rep qq125 z.p qq126) => have qq134 := (fun (qq128 : Reidx qq125) (qq129 : (i : ShelfModel.Sample) → Flyer
                    (qq126 (qq128.run i)).toScenery) (qq130 : Rep qq128.stage f qq129) => have qq131 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => qq126 (qq128.run i))
                    (@Transfer.Prog.models_empty qq128.stage) (Rep.reidx qq127 qq128) :); have qq132 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ qq129 qq131 qq130 :);
                    have qq133 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Sharp.discFactor (Stamp.m ρ.2.s (Scenery.n ρ.1.2.toScenery))) _ qq12 _ qq132 (@Transfer.tr_std qq128.stage Type ℝ) :);
                    (Transfer.doneBase qq128.stage _ qq133 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType qq125 _ _ _ _ (@Transfer.Prog.models_push qq125 (PUnit.{1}) _ _ _ z.p _ qq126
                    (@Transfer.Prog.models_empty qq125) qq127)) qq134 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq125 (Type 2) Production) qq136 :)
                  have qq141 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.rd (Playhouse.k z)) 2
                  have qq147 := @instMulHy._proof_1 ℝ Real.instMul (Playhouse.coeff z) (Playhouse.trouble (s f))
                  have qq150 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 2 qq60
                  have qq164 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv qq59 qq60
                  have qq165 := @instMulHy._proof_1 ℝ Real.instMul (Playhouse.coeff z) qq58
                  have qq166 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 6 (Playhouse.fader z)
                  have qq190 := fun (qq1 : ShelfModel.Stage) => have qq188 := (fun (qq2 : ShelfModel.Sample → Production) (qq3 : Rep qq1 z.p qq2) => have qq186 := (fun (qq4 : Reidx qq1) (qq5 : ∀ (i : ShelfModel.Sample), qq2
                    (qq4.run i) = qq2 (qq4.run i)) => have qq182 := (fun (qq6 : Reidx qq4.stage) (qq7 : (i : ShelfModel.Sample) → Flyer (qq2 (qq4.run (qq6.run i))).toScenery) => let qq9 := (qq6.stage :); fun (qq8 : Rep qq9 f qq7) =>
                    have qq32 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => qq2 (qq4.run (qq6.run i))) (@Transfer.Prog.models_empty qq9) (Rep.reidx (Rep.reidx qq3 qq4) qq6) :);
                    have qq33 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ qq7 qq32 qq8 :); have qq65 := (Transfer.Prog.rep_read _ _ _ _ _ (@s._proof_1 z f) _ qq33 :);
                    have qq66 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (s f) _ (fun i => (qq7 i).s) (@Transfer.Prog.models_empty qq9) qq65 :); have qq68 := (Transfer.Prog.models_push _ (fun ρ => Production)
                    (fixed Production) _ z.p _ (fun i => qq2 (qq4.run (qq6.run i))) (@Transfer.Prog.models_empty qq9) (Rep.reidx (Rep.reidx qq3 qq4) qq6) :); have qq69 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ qq68 :);
                    have qq70 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ qq67 _ (fun i => (qq2 (qq4.run (qq6.run i))).toScenery) (@Transfer.Prog.models_empty qq9) qq69 :);
                    have qq71 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 qq67) _ qq70 :); have qq72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq36 _ (fun i => (qq2 (qq4.run (qq6.run i))).dial.n) qq66 qq71 :);
                    have qq73 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1 (s f) qq36) _ qq72 :); have qq74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Slot.m (s f) qq36) _ (fun i => Stamp.m (qq7 i).s (qq2 (qq4.run
                    (qq6.run i))).dial.n) (@Transfer.Prog.models_empty qq9) qq73 :); have qq75 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ qq37 _ (fun i => Nat.cast (Stamp.m (qq7 i).s (qq2 (qq4.run (qq6.run i))).dial.n))
                    (@Transfer.Prog.models_empty qq9) (Transfer.Prog.rep_read _ _ _ _ _ qq64 _ qq74) :); have qq78 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 (s f)) _ qq66 :); have qq79 := (Transfer.Prog.models_push _ (fun ρ =>
                    Band) (fixed Band) _ (Slot.I (s f)) _ (fun i => (qq7 i).s.toBand) (@Transfer.Prog.models_empty qq9) qq78 :); have qq80 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I (s f))) _ qq79 :);
                    have qq81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ (Slot.a (s f)) _ (fun i => (qq7 i).s.a) (@Transfer.Prog.models_empty qq9) qq80 :); have qq82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ ((Slot.a
                    (s f))⁻¹) _ (fun i => (qq7 i).s.a⁻¹) (@Transfer.Prog.models_empty qq9) (Transfer.Prog.rep_read _ _ _ _ _ qq77 _ qq81) :); have qq84 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I (s f))) _ qq79 :);
                    have qq85 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ (Slot.b (s f)) _ (fun i => (qq7 i).s.b) (@Transfer.Prog.models_empty qq9) qq84 :); have qq86 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ ((Slot.b
                    (s f))⁻¹) _ (fun i => (qq7 i).s.b⁻¹) qq82 (Transfer.Prog.rep_read _ _ _ _ _ qq83 _ qq85) :); have qq87 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ (Playhouse.amp (s f)) _ (fun i =>
                    (qq7 i).s.a⁻¹ - (qq7 i).s.b⁻¹) qq75 (Transfer.Prog.rep_read _ _ _ _ _ qq76 _ qq86) :); have qq88 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ qq38 _ (fun i => Nat.cast (Stamp.m (qq7 i).s (qq2 (qq4.run
                    (qq6.run i))).dial.n) * ((qq7 i).s.a⁻¹ - (qq7 i).s.b⁻¹)) (@Transfer.Prog.models_empty qq9) (Transfer.Prog.rep_read _ _ _ _ _ qq63 _ qq87) :); have qq89 := (Transfer.Prog.rep_read _ _ _ _ _
                    (snapshot._proof_1 qq67) _ qq70 :); have qq90 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((Playhouse.high z).k) _ (fun i => (qq2 (qq4.run (qq6.run i))).toStationField)
                    (@Transfer.Prog.models_empty qq9) qq89 :); have qq91 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_3 qq67) _ qq70 :); have qq92 := (Transfer.Prog.models_push _ (fun ρ => Kit ρ.2.K) (NF.kits
                    (Playhouse.high z).k) _ ((Playhouse.high z).kit) _ (fun i => (qq2 (qq4.run (qq6.run i))).kit) qq90 qq91 :); have qq93 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.overhead._proof_3 (Playhouse.high z)) _ qq92 :);
                    have qq94 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ qq39 _ (fun i => Kit.surcharge (qq2 (qq4.run (qq6.run i))).kit) (@Transfer.Prog.models_empty qq9) qq93 :); have qq97 := (Transfer.Prog.rep_read _ _ _ _ _
                    (@hnatCast._proof_1 ℝ Real.instNatCast qq36) _ (@Transfer.Prog.models_push qq9 (PUnit.{1}) _ _ _ qq36 _ _ (@Transfer.Prog.models_empty qq9) qq71) :); have qq98 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _
                    (hnatCast qq36) _ (fun i => Nat.cast (qq2 (qq4.run (qq6.run i))).dial.n) (@Transfer.Prog.models_empty qq9) qq97 :); have qq101 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 qq39) _
                    (@Transfer.Prog.models_push qq9 _ _ qq12 _ qq39 _ _ (@Transfer.Prog.models_push qq9 (PUnit.{1}) _ qq12 _ _ _ _ (@Transfer.Prog.models_empty qq9) (@Transfer.tr_std qq9 ℝ _)) qq93) :);
                    have qq106 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Playhouse.Pod z)) _ (@Transfer.Prog.models_push qq9 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq9) (@Transfer.Prog.rep_readType qq9 _ _ _ _
                    (@Transfer.Prog.models_push qq9 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq9) (Rep.reidx (Rep.reidx qq3 qq4) qq6)))) :); have qq107 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard
                    (Playhouse.Pod z)) _ (fun i => Nat.card (Scenery.Pad (qq2 (qq4.run (qq6.run i))).toScenery)) (@Transfer.Prog.models_empty qq9) qq106 :); have qq108 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ qq44 _ (fun i =>
                    Nat.cast (Nat.card (Scenery.Pad (qq2 (qq4.run (qq6.run i))).toScenery))) (@Transfer.Prog.models_empty qq9) (Transfer.Prog.rep_read _ _ _ _ _ qq105 _ qq107) :); have qq109 := (Transfer.Prog.models_push _ (fun ρ =>
                    ℝ) qq12 _ 1 _ (fun i => 1) qq108 (@Transfer.tr_std qq9 ℝ 1) :); have qq110 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd qq44 1) _ qq109 :); have qq111 := (Transfer.Prog.models_push _ (fun ρ =>
                    ℝ) qq12 _ qq45 _ (fun i => Nat.cast (Nat.card (Scenery.Pad (qq2 (qq4.run (qq6.run i))).toScenery)) + 1) (@Transfer.Prog.models_empty qq9) qq110 :); have qq112 := (Transfer.Prog.rep_read _ _ _ _ _
                    (hlog._proof_1 qq45) _ qq111 :); have qq116 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.fader._proof_1 z) _ qq32 :); have qq139 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq138) _ qq33 :);
                    have qq140 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ (factor f) _ (fun i => Sharp.discFactor (Stamp.m (qq7 i).s (Scenery.n (qq2 (qq4.run (qq6.run i))).toScenery))) (@Transfer.Prog.models_empty qq9) qq139 :);
                    have qq142 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.rd._proof_1 (Playhouse.k z)) _ (@Transfer.Prog.models_push qq9 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq9) qq89) :);
                    have qq143 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ (NF.rd (Playhouse.k z)) _ (fun i => rdLog (qq2 (qq4.run (qq6.run i))).K) (@Transfer.Prog.models_empty qq9) qq142 :);
                    have qq144 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ 2 _ (fun i => Nat.cast 2) qq143 (@Transfer.tr_std qq9 ℝ (Nat.cast 2)) :); have qq145 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ qq52 _ (fun i =>
                    rdLog (qq2 (qq4.run (qq6.run i))).K / Nat.cast 2) qq140 (Transfer.Prog.rep_read _ _ _ _ _ qq141 _ qq144) :); have qq146 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ qq53 _ (fun i => Sharp.discFactor (Stamp.m
                    (qq7 i).s (Scenery.n (qq2 (qq4.run (qq6.run i))).toScenery)) * (rdLog (qq2 (qq4.run (qq6.run i))).K / Nat.cast 2)) (@Transfer.Prog.models_empty qq9) (Transfer.Prog.rep_read _ _ _ _ _ qq124 _ qq145) :);
                    have qq148 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.coeff._proof_1 z) _ qq32 :); have qq149 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ (Playhouse.coeff z) _ (fun i => Scenery.coeff (qq2 (qq4.run
                    (qq6.run i))).toScenery) (@Transfer.Prog.models_empty qq9) qq148 :); have qq151 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty qq9) (@Transfer.tr_std qq9 ℝ
                    (Nat.cast 2)) :); have qq152 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 (Slot.I (s f))) _ qq79 :); have qq153 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ qq60 _ (fun i => Band.ell
                    (qq7 i).s.toBand) qq151 qq152 :); have qq154 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ (2 / qq60) _ (fun i => Nat.cast 2 / Band.ell (qq7 i).s.toBand) (@Transfer.Prog.models_empty qq9)
                    (Transfer.Prog.rep_read _ _ _ _ _ qq150 _ qq153) :); have qq155 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (2 / qq60)) _ qq154 :); have qq156 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _
                    (Playhouse.trouble (s f)) _ (fun i => Real.log (Nat.cast 2 / Band.ell (qq7 i).s.toBand)) qq149 qq155 :); have qq157 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ qq54 _ (fun i => Scenery.coeff (qq2 (qq4.run
                    (qq6.run i))).toScenery * Real.log (Nat.cast 2 / Band.ell (qq7 i).s.toBand)) qq146 (Transfer.Prog.rep_read _ _ _ _ _ qq147 _ qq156) :); have qq158 := (Transfer.Prog.rep_read _ _ _ _ _
                    (@instAddHy._proof_1 ℝ Real.instAdd qq53 qq54) _ qq157 :); have qq159 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ qq55 _ (fun i => Sharp.discFactor (Stamp.m (qq7 i).s (Scenery.n (qq2 (qq4.run
                    (qq6.run i))).toScenery)) * (rdLog (qq2 (qq4.run (qq6.run i))).K / Nat.cast 2) + Scenery.coeff (qq2 (qq4.run (qq6.run i))).toScenery * Real.log (Nat.cast 2 / Band.ell (qq7 i).s.toBand)) qq75 qq158 :);
                    have qq160 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul qq37 qq55) _ qq159 :); have qq167 := (Transfer.Prog.rep_read _ _ _ _ _ qq166 _ (@Transfer.Prog.models_push qq9
                    (PUnit.{1}) _ qq12 _ _ _ _ (@Transfer.Prog.models_empty qq9) qq116) :); have qq168 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ qq58 _ ((fun i => Nat.cast (Scenery.N (qq2 (qq4.run
                    (qq6.run i))).toScenery) ^ 6 : (ShelfModel.Sample → ℝ)) :) qq149 qq167 :); have qq169 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ qq59 _ (fun i => Scenery.coeff (qq2 (qq4.run (qq6.run i))).toScenery * Nat.cast
                    (Scenery.N (qq2 (qq4.run (qq6.run i))).toScenery) ^ 6 :) (@Transfer.Prog.models_empty qq9) (Transfer.Prog.rep_read _ _ _ _ _ qq165 _ qq168) :); have qq170 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ qq60 _
                    (fun i => Band.ell (qq7 i).s.toBand) qq169 qq152 :); have qq180 := (fun (qq10 : ShelfModel.Sample → ℝ) (qq11 : Rep qq9 t qq10) => have qq34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ t _ qq10 qq33 qq11 :);
                    have qq35 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq31) _ qq34 :); have qq99 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ t _ qq10 qq98 qq11 :); have qq100 := (Transfer.Prog.models_push _
                    (fun ρ => ℝ) qq12 _ qq40 _ (fun i => Nat.cast (qq2 (qq4.run (qq6.run i))).dial.n * qq10 i) (@Transfer.Prog.models_empty qq9) (Transfer.Prog.rep_read _ _ _ _ _ qq96 _ qq99) :); have qq102 := (Transfer.Prog.models_push _
                    (fun ρ => ℝ) qq12 _ qq42 _ (fun i => Nat.cast 2 * Kit.surcharge (qq2 (qq4.run (qq6.run i))).kit) qq100 qq101 :); have qq103 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd qq40 qq42) _ qq102 :);
                    have qq104 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ qq43 _ (fun i => Nat.cast (qq2 (qq4.run (qq6.run i))).dial.n * qq10 i + Nat.cast 2 * Kit.surcharge (qq2 (qq4.run (qq6.run i))).kit)
                    (@Transfer.Prog.models_empty qq9) qq103 :); have qq113 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ qq46 _ (fun i => Real.log (Nat.cast (Nat.card (Scenery.Pad (qq2 (qq4.run
                    (qq6.run i))).toScenery)) + 1)) qq104 qq112 :); have qq114 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd qq43 qq46) _ qq113 :); have qq115 := (Transfer.Prog.models_push _ (fun ρ =>
                    ℝ) qq12 _ qq47 _ (fun i => Nat.cast (qq2 (qq4.run (qq6.run i))).dial.n * qq10 i + Nat.cast 2 * Kit.surcharge (qq2 (qq4.run (qq6.run i))).kit + Real.log (Nat.cast (Nat.card (Scenery.Pad (qq2 (qq4.run
                    (qq6.run i))).toScenery)) + 1)) (@Transfer.Prog.models_empty qq9) qq114 :); have qq117 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ (Playhouse.fader z) _ (fun i => Nat.cast (Scenery.N (qq2 (qq4.run
                    (qq6.run i))).toScenery)) qq115 qq116 :); have qq118 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ qq48 _ (fun i => Nat.cast (qq2 (qq4.run (qq6.run i))).dial.n * qq10 i + Nat.cast 2 * Kit.surcharge (qq2 (qq4.run
                    (qq6.run i))).kit + Real.log (Nat.cast (Nat.card (Scenery.Pad (qq2 (qq4.run (qq6.run i))).toScenery)) + 1) + Nat.cast (Scenery.N (qq2 (qq4.run (qq6.run i))).toScenery)) (@Transfer.Prog.models_empty qq9)
                    (Transfer.Prog.rep_read _ _ _ _ _ qq95 _ qq117) :); have qq119 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ 10 _ (fun i => Nat.cast 10) qq118 (@Transfer.tr_std qq9 ℝ (Nat.cast 10)) :);
                    have qq120 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd qq48 10) _ qq119 :); have qq121 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ qq50 _ (fun i => Nat.cast (qq2 (qq4.run
                    (qq6.run i))).dial.n * qq10 i + Nat.cast 2 * Kit.surcharge (qq2 (qq4.run (qq6.run i))).kit + Real.log (Nat.cast (Nat.card (Scenery.Pad (qq2 (qq4.run (qq6.run i))).toScenery)) + 1) + Nat.cast (Scenery.N (qq2 (qq4.run
                    (qq6.run i))).toScenery) + Nat.cast 10) qq94 qq120 :); have qq122 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd qq39 qq50) _ qq121 :); have qq123 := (Transfer.Prog.models_push _ (fun ρ =>
                    ℝ) qq12 _ qq51 _ (fun i => Kit.surcharge (qq2 (qq4.run (qq6.run i))).kit + (Nat.cast (qq2 (qq4.run (qq6.run i))).dial.n * qq10 i + Nat.cast 2 * Kit.surcharge (qq2 (qq4.run (qq6.run i))).kit + Real.log (Nat.cast (Nat.card
                    (Scenery.Pad (qq2 (qq4.run (qq6.run i))).toScenery)) + 1) + Nat.cast (Scenery.N (qq2 (qq4.run (qq6.run i))).toScenery) + Nat.cast 10)) (@Transfer.Prog.models_empty qq9) qq122 :);
                    have qq161 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ qq56 _ (fun i => Nat.cast (Stamp.m (qq7 i).s (qq2 (qq4.run (qq6.run i))).dial.n) * (Sharp.discFactor (Stamp.m (qq7 i).s (Scenery.n (qq2 (qq4.run
                    (qq6.run i))).toScenery)) * (rdLog (qq2 (qq4.run (qq6.run i))).K / Nat.cast 2) + Scenery.coeff (qq2 (qq4.run (qq6.run i))).toScenery * Real.log (Nat.cast 2 / Band.ell (qq7 i).s.toBand))) qq123 qq160 :);
                    have qq162 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd qq51 qq56) _ qq161 :); have qq163 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ qq57 _ (fun i => Kit.surcharge (qq2 (qq4.run
                    (qq6.run i))).kit + (Nat.cast (qq2 (qq4.run (qq6.run i))).dial.n * qq10 i + Nat.cast 2 * Kit.surcharge (qq2 (qq4.run (qq6.run i))).kit + Real.log (Nat.cast (Nat.card (Scenery.Pad (qq2 (qq4.run
                    (qq6.run i))).toScenery)) + 1) + Nat.cast (Scenery.N (qq2 (qq4.run (qq6.run i))).toScenery) + Nat.cast 10) + Nat.cast (Stamp.m (qq7 i).s (qq2 (qq4.run (qq6.run i))).dial.n) * (Sharp.discFactor (Stamp.m (qq7 i).s
                    (Scenery.n (qq2 (qq4.run (qq6.run i))).toScenery)) * (rdLog (qq2 (qq4.run (qq6.run i))).K / Nat.cast 2) + Scenery.coeff (qq2 (qq4.run (qq6.run i))).toScenery * Real.log (Nat.cast 2 / Band.ell (qq7 i).s.toBand)))
                    (@Transfer.Prog.models_empty qq9) qq162 :); have qq171 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ qq61 _ (fun i => Scenery.coeff (qq2 (qq4.run (qq6.run i))).toScenery * Nat.cast (Scenery.N (qq2 (qq4.run
                    (qq6.run i))).toScenery) ^ 6 / Band.ell (qq7 i).s.toBand :) qq163 (Transfer.Prog.rep_read _ _ _ _ _ qq164 _ qq170) :); have qq172 := (Transfer.Prog.rep_read _ _ _ _ _
                    (@instAddHy._proof_1 ℝ Real.instAdd qq57 qq61) _ qq171 :); have qq173 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq12 _ qq62 _ (fun i => Kit.surcharge (qq2 (qq4.run (qq6.run i))).kit + (Nat.cast (qq2 (qq4.run
                    (qq6.run i))).dial.n * qq10 i + Nat.cast 2 * Kit.surcharge (qq2 (qq4.run (qq6.run i))).kit + Real.log (Nat.cast (Nat.card (Scenery.Pad (qq2 (qq4.run (qq6.run i))).toScenery)) + 1) + Nat.cast (Scenery.N (qq2 (qq4.run
                    (qq6.run i))).toScenery) + Nat.cast 10) + Nat.cast (Stamp.m (qq7 i).s (qq2 (qq4.run (qq6.run i))).dial.n) * (Sharp.discFactor (Stamp.m (qq7 i).s (Scenery.n (qq2 (qq4.run (qq6.run i))).toScenery)) * (rdLog (qq2 (qq4.run
                    (qq6.run i))).K / Nat.cast 2) + Scenery.coeff (qq2 (qq4.run (qq6.run i))).toScenery * Real.log (Nat.cast 2 / Band.ell (qq7 i).s.toBand)) + Scenery.coeff (qq2 (qq4.run (qq6.run i))).toScenery * Nat.cast (Scenery.N (qq2
                    (qq4.run (qq6.run i))).toScenery) ^ 6 / Band.ell (qq7 i).s.toBand :) qq88 qq172 :); have qq174 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul qq38 qq62) _ qq173 :);
                    have qq175 := (Transfer.tr_eq _ _ (Advert.due f t) (Playhouse.due z (s f) qq51 qq53) _ _ qq35 qq174 :); have qq178 := (fun (qq176 : ShelfModel.Sample) => @qqq0 (qq2 (qq4.run (qq6.run qq176))) (qq7 qq176) (qq10 qq176) :);
                    (Transfer.doneBase qq9 _ (Transfer.finish _ _ qq175 qq178) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq9 Type ℝ) qq180 :) :); have qq183 := (Transfer.Prog.models_push _ (fun ρ => Production)
                    (fixed Production) _ z.p _ (fun i => qq2 (qq4.run i)) (@Transfer.Prog.models_empty qq4.stage) (Rep.reidx qq3 qq4) :); have qq184 := (Transfer.Prog.rep_readType _ (fun ρ => Flyer ρ.2.toScenery) _ _ qq183 :);
                    (@Transfer.discharge.{0} qq4.stage (Transfer.charge ShelfModel.Stage.first qq12 t) (Advert.due f t = Playhouse.due z (s f) qq51 qq53) (Playhouse.Adverts z) f (fun i => Flyer (qq2
                    (qq4.run i)).toScenery) qq184 qq182 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ qq3 qq3) qq186 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Production) qq188 :)
                  exact Transfer.doneClose _ _ qq190); clear f due h t q w; intro P f t); rfl
  rw [e]
  refine z.due_value f.s h.normal.1 (by (set_option backward.isDefEq.respectTransparency false in
                                         let qq2 := factor f
                                         have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         let qq4 := NF.rd (Playhouse.k z) / 2
                                         let qq5 := qq2 * qq4
                                         have qq7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let qq8 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq7 }
                                         let qq9 := Q 300000000
                                         have qq11 := fun (qq6 : Tropic.Good qq8 false false qq9) => @Iff.mp (0 < qq9) (¬Tropic.Good qq8 true true qq9) (Tropic.Op.ltNot qq8 (Tropic.Step.zero qq8) qq9) (@And.left _ _ (@Q_large _))
                                           (Tropic.Step.of_zero qq8 qq9 true qq6)
                                         let qq12 := Tropic.Step.one qq8
                                         have qq13 := Tropic.Step.cmp_link qq8 (Scale.v StageSize.R) qq9 qq12 (@And.right _ _ (@QS_cmp _)) qq11
                                         let qq14 := Scale.v Ceiling
                                         let qq15 := Tropic.Mag.join qq8 qq14 qq9
                                         let qq16 := Scale.v (EjS 50)
                                         let qq17 := Tropic.Step.cost qq8 qq16
                                         let qq18 := Tropic.Op.sub qq8 2 qq14
                                         let qq19 := Tropic.Step.cost qq8 (Scale.v StageSize.R)
                                         have qq20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                         let qq21 := Tropic.Op.sub qq8 qq2 4
                                         let qq22 := Q 510000000
                                         let qq23 := Tropic.Op.inv qq8 2
                                         let qq24 := Ej 0
                                         let qq25 : (Tropic.Basis qq8) := { base := 31, env := Tropic.fork qq8 12 (Tropic.fork qq8 5 (Tropic.fork qq8 2 (Tropic.fork qq8 0 (fun h => qq17) (Tropic.fork qq8 1 (fun h =>
                                                                              Tropic.Step.cost qq8 qq14) fun h => qq14)) (Tropic.fork qq8 3 (fun h => qq16) (Tropic.fork qq8 4 (fun h => qq18) fun h => qq19))) (Tropic.fork qq8 8
                                                                              (Tropic.fork qq8 6 (fun h => qq12) (Tropic.fork qq8 7 (fun h => Scale.v StageSize.R) fun h => qq5)) (Tropic.fork qq8 10 (Tropic.fork qq8 9 (fun h => qq2) fun h =>
                                                                              qq4) (Tropic.fork qq8 11 (fun h => NF.rd (Playhouse.k z)) fun h => qq21)))) (Tropic.fork qq8 18 (Tropic.fork qq8 15 (Tropic.fork qq8 13 (fun h => qq22)
                                           (Tropic.fork qq8 14 (fun h => Ej 50) fun h => 2)) (Tropic.fork qq8 16 (fun h => qq23) (Tropic.fork qq8 17 (fun h => Tropic.Op.sub qq8 qq24 (Ej 50)) fun h => qq24))) (Tropic.fork qq8 21
                                           (Tropic.fork qq8 19 (fun h => Tropic.Op.sub qq8 qq24 qq22) (Tropic.fork qq8 20 (fun h => Tropic.Op.sub qq8 qq14 qq16) fun h => Tropic.Step.cost qq8 qq24)) (Tropic.fork qq8 23 (Tropic.fork qq8 22
                                           (fun h => Tropic.Op.sub qq8 2 (Scale.v StageSize.R)) fun h => qq9) (Tropic.fork qq8 24 (fun h => 4) fun h => Tropic.Op.sub qq8 qq12 qq2)))) }
                                         have qq26 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq8 qq25 6 qq12 31 rfl rfl)
                                         have qq27 := Tropic.Mag.ofUnit _ _ qq15 _ (Tropic.Mag.negUnit _ _ _ qq26)
                                         have qq28 := Tropic.spot_intro qq8 qq25 11 (NF.rd (Playhouse.k z)) 31 rfl rfl
                                         let qq30 := Tropic.Step.two qq8
                                         have qq31 := Tropic.Op.flipMul qq8 (NF.rd (Playhouse.k z)) qq23 qq4 (Tropic.Op.divRow qq8 (NF.rd (Playhouse.k z)) 2)
                                         have qq32 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow qq8 2)
                                         have qq33 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq8 qq25 10 qq4 31 rfl rfl) _ _ qq28 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ qq31 qq32)
                                         have qq34 := Tropic.Lin.ofZero _ _ false qq4 _ (Tropic.Lin.rzNeg _ _ _ qq33)
                                         have qq43 := Tropic.spot_intro qq8 qq25 7 (Scale.v StageSize.R) 31 rfl rfl
                                         have qq45 := Tropic.Mag.ofUnit _ _ qq30 _ (Tropic.Mag.negUnit _ _ _ qq26)
                                         have qq48 := fun (qq46 : Tropic.Good qq8 false false qq19) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq46)
                                         have qq52 := @Iff.mp _ (¬Tropic.Cmp qq8 qq30 qq9 qq12) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                         have qq53 := Tropic.checked qq8 qq25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 31 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 23))))) 31 rfl rfl
                                         have qq55 := fun (qq44 : Tropic.Cmp qq8 qq30 qq19 qq12) => have qq49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq25 5 qq19 31 rfl rfl) _ _
                                           (Tropic.spot_intro qq8 qq25 6 qq12 31 rfl rfl) qq44 qq48 (Tropic.Mag.rootMark qq8 qq30) :); have qq50 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq8 qq25 5 qq19 31 rfl rfl) _
                                           (Tropic.Mag.plus _ _ _ _ qq45 _ qq49) (@Tropic.checked qq8 qq25 _ 31 rfl rfl) :); have qq51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq25 23 qq9 31 rfl rfl) _ _
                                           (Tropic.spot_intro qq8 qq25 6 qq12 31 rfl rfl) (@And.right _ _ (@QS_cmp _)) qq11 qq50 :); have qq54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq8 qq25 6 qq12 31 rfl rfl) _ _
                                           (Tropic.spot_intro qq8 qq25 23 qq9 31 rfl rfl) qq52 qq13 _ qq51 qq53 :); (Tropic.Mag.finish _ _ qq54 :)
                                         have qq56 := Tropic.Mag.weak _ _ _ qq30 _ _ (Tropic.spot_intro qq8 qq25 5 qq19 31 rfl rfl) _ _ qq43 (Tropic.Step.cost_ub _ _ qq55) qq48 (Tropic.Mag.twoMark qq8 qq15)
                                         have qq58 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq8 qq25 15 2 31 rfl rfl) _ _ (Tropic.spot_intro qq8 qq25 6 qq12 31 rfl rfl) _ _ (Tropic.Op.castRow qq8 2)
                                         have qq59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes qq8 qq25 _ (@Tropic.Lin.rzNeg qq8 qq25 _ (@Tropic.Lin.rscale qq8 qq25 qq23 _ (Tropic.spot_intro qq8 qq25 16 qq23 31 rfl rfl) qq12 _
                                           (Tropic.spot_intro qq8 qq25 6 qq12 31 rfl rfl) 2 1 qq32)) 2) _ (@Tropic.Lin.radd qq8 qq25 _ _ (@Tropic.spot_intro qq8 qq25 22 _ 31 rfl rfl) _ _ qq43 _ _ (Tropic.spot_intro qq8 qq25 15 2 31 rfl rfl)
                                           (@Tropic.Op.subRow qq8 _ _))
                                         have qq60 := Tropic.Lin.ofZero _ _ true qq23 _ (Tropic.Lin.rzPlus _ _ _ qq58 _ qq59)
                                         have qq61 := Tropic.spot_intro qq8 qq25 22 (Tropic.Op.sub qq8 2 (Scale.v StageSize.R)) 31 rfl rfl
                                         have qq62 := @Iff.mp _ (Tropic.Good qq8 true true (Tropic.Op.sub qq8 2 (Scale.v StageSize.R))) (Tropic.Op.leSub qq8 2 (Scale.v StageSize.R)) (Scale.two_le (QS 300000000))
                                         have qq65 := fun (qq57 : ¬Tropic.Promo qq8 true qq23 (Scale.v StageSize.R)) => have qq63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))
                                           (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq43 qq57) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 22))) (Tropic.Lin.ofGood _ _ _ qq23 _ _ _ qq61 qq62) :);
                                           (Tropic.Lin.finish qq8 qq25 true qq23 true (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.spot_intro qq8 qq25 16 qq23 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 6)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 16)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 6)) 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 31 22)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 22))))) (Tropic.Lin.plus _ _ _ _ _ qq60 _ qq63) 3 (@Tropic.checked qq8 qq25 _ 31 rfl rfl) (Tropic.Op.scalePos _ _ _ _ qq32) :)
                                         have qq66 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq65)
                                         have qq69 := fun (qq67 : Tropic.Good qq8 false false qq23) => Tropic.Op.scalePos _ _ _ _ qq32 (Tropic.Step.of_zero _ _ true qq67)
                                         have qq70 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark qq8 qq15)
                                         have qq71 := Tropic.Mag.weak _ _ _ _ _ _ qq43 _ _ (Tropic.spot_intro qq8 qq25 6 qq12 31 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ qq30 _ _ qq66 qq69) qq70
                                         have qq72 := Tropic.Mag.plus _ _ _ _ qq27 _ (Tropic.Mag.plus _ _ _ _ qq56 _ qq71)
                                         have qq73 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq8 qq25 5 qq19 31 rfl rfl) _ qq72 (@Tropic.checked qq8 qq25 _ 31 rfl rfl)
                                         have qq78 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq8 qq25 12 qq21 31 rfl rfl) _ _ (Tropic.spot_intro qq8 qq25 24 4 31 rfl rfl) _ _ (Tropic.spot_intro qq8 qq25 9 qq2 31 rfl rfl)
                                           (Tropic.Op.subRow qq8 qq2 4)
                                         have qq79 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq8 qq25 _ (@Tropic.Lin.rscale qq8 qq25 _ _ (@Tropic.spot_intro qq8 qq25 24 _ 31 rfl rfl) qq12 _
                                           (Tropic.spot_intro qq8 qq25 6 qq12 31 rfl rfl) 1 4 (@Tropic.Op.castRow qq8 4))) _ qq78
                                         have qq80 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes qq8 qq25 _ (@Tropic.Lin.rscale qq8 qq25 qq23 _ (Tropic.spot_intro qq8 qq25 16 qq23 31 rfl rfl) qq12 _
                                           (Tropic.spot_intro qq8 qq25 6 qq12 31 rfl rfl) 2 1 qq32) 4) _ qq79
                                         have qq82 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark qq8 qq15)
                                         have qq83 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq8 qq25 1 _ 31 rfl rfl) qq82
                                         have qq85 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq8 qq25 4 qq18 31 rfl rfl) _ _ (Tropic.spot_intro qq8 qq25 2 qq14 31 rfl rfl) _ _ (Tropic.spot_intro qq8 qq25 15 2 31 rfl rfl)
                                           (Tropic.Op.subRow qq8 2 qq14)
                                         have qq86 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes qq8 qq25 _ (@Tropic.Lin.rzNeg qq8 qq25 _ (@Tropic.Lin.rscale qq8 qq25 qq23 _ (Tropic.spot_intro qq8 qq25 16 qq23 31 rfl rfl) qq12 _
                                           (Tropic.spot_intro qq8 qq25 6 qq12 31 rfl rfl) 2 1 qq32)) 2) _ qq85
                                         have qq87 := Tropic.Lin.ofZero _ _ true qq23 _ (Tropic.Lin.rzPlus _ _ _ qq58 _ qq86)
                                         have qq89 := @Iff.mp _ (Tropic.Good qq8 true true qq18) (Tropic.Op.leSub qq8 2 qq14) (Scale.two_le Ceiling)
                                         have qq90 := Tropic.Lin.ofGood _ _ _ qq23 _ _ _ (Tropic.spot_intro qq8 qq25 4 qq18 31 rfl rfl) qq89
                                         have qq93 := fun (qq84 : ¬Tropic.Promo qq8 true qq23 qq14) => have qq88 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq8 qq25 2 qq14 31 rfl rfl) qq84 :);
                                           have qq91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) qq88 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))) qq90 :);
                                           (Tropic.Lin.finish qq8 qq25 true qq23 true (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.spot_intro qq8 qq25 16 qq23 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 6)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 16)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 6)) 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 31 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Lin.plus _ _ _ _ _ qq87 _ qq91) 3 (@Tropic.checked qq8 qq25 _ 31 rfl rfl) (Tropic.Op.scalePos _ _ _ _ qq32) :)
                                         have qq94 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq93)
                                         have qq95 := Tropic.Mag.weak _ _ _ qq30 _ _ (Tropic.spot_intro qq8 qq25 2 qq14 31 rfl rfl) _ _ (@Tropic.spot_intro qq8 qq25 1 _ 31 rfl rfl) (Tropic.Step.cost_lb qq8 qq14)
                                           (Tropic.Step.cmp_link _ qq30 _ _ qq94 qq69) (Tropic.Mag.twoMark qq8 qq15)
                                         have qq102 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
                                         have qq103 := @Iff.mp _ (¬Tropic.Cmp qq8 qq24 (Ej 50) qq12) (@Iff.refl _) qq102
                                         have qq105 := Tropic.Mag.ofUnit _ _ qq9 _ (Tropic.Mag.negUnit _ _ _ qq26)
                                         have qq108 := fun (qq106 : Tropic.Good qq8 false false qq17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq106)
                                         have qq113 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq8 qq25 _ _ (@Tropic.spot_intro qq8 qq25 17 _ 31 rfl rfl) _ _ (Tropic.spot_intro qq8 qq25 14 (Ej 50) 31 rfl rfl) qq24 _
                                           (@Tropic.spot_intro qq8 qq25 18 qq24 31 rfl rfl) (@Tropic.Op.subRow qq8 qq24 _)) _ (@Tropic.Lin.rzNeg qq8 qq25 _ (@Tropic.Lin.radd qq8 qq25 _ _ (@Tropic.spot_intro qq8 qq25 19 _ 31 rfl rfl) qq22 _
                                           (Tropic.spot_intro qq8 qq25 13 qq22 31 rfl rfl) qq24 _ (@Tropic.spot_intro qq8 qq25 18 qq24 31 rfl rfl) (@Tropic.Op.subRow qq8 qq24 qq22)))
                                         have qq116 := Tropic.spot_intro qq8 qq25 17 (Tropic.Op.sub qq8 qq24 (Ej 50)) 31 rfl rfl
                                         have qq117 := @Iff.mp _ (Tropic.Good qq8 true true (Tropic.Op.sub qq8 qq24 (Ej 50))) (Tropic.Op.leSub qq8 qq24 (Ej 50)) (@And.left _ _ (@Ej_trigger _))
                                         have qq118 := @Iff.mp _ (Tropic.Good qq8 false false (Tropic.Op.sub qq8 qq24 qq22)) (Tropic.Op.eqSub qq8 qq24 qq22) (And.left (And.right (Ej_trigger 0)))
                                         have qq119 := Tropic.Lin.ofGood _ _ _ qq22 _ _ _ (@Tropic.spot_intro qq8 qq25 19 _ 31 rfl rfl) (Tropic.Step.of_zero _ _ false qq118)
                                         have qq120 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Lin.ofGood _ _ _ qq22 _ _ _ qq116 qq117) (Tropic.Pack.spot (Nat.pow 31 19)) qq119
                                         have qq122 := fun (qq112 : ¬Tropic.Promo qq8 true qq22 (Ej 50)) => have qq114 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq8 qq25 14 (Ej 50) 31 rfl rfl) qq112 :);
                                           have qq115 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq22 _ qq113) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) qq114 :);
                                           (Tropic.Lin.finish qq8 qq25 true qq22 true (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.spot_intro qq8 qq25 13 qq22 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 19)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 31 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.spot (Nat.pow 31 19)))) (Tropic.Lin.plus _ _ _ _ _ qq115 _ qq120) 0
                                              (@Tropic.checked qq8 qq25 _ 31 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot qq8 _ qq22) (@And.left _ _ (@Q_large _))) :)
                                         have qq123 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq122)
                                         have qq124 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 510000000 rfl
                                         have qq125 := @Iff.mp _ (¬Tropic.Cmp qq8 qq9 qq22 qq12) (@Iff.refl _) (Q_gap qq124)
                                         have qq126 := Tropic.Mag.weak _ _ _ qq30 _ _ (Tropic.spot_intro qq8 qq25 13 qq22 31 rfl rfl) _ _ (Tropic.spot_intro qq8 qq25 14 (Ej 50) 31 rfl rfl) qq123 (Tropic.Step.cmp_z _ _ _ _ qq125)
                                           (Tropic.Mag.twoMark qq8 qq9)
                                         have qq127 := Tropic.checked qq8 qq25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 31 13)))))) 31 rfl rfl
                                         have qq129 := fun (qq104 : Tropic.Cmp qq8 qq30 qq17 qq12) => have qq109 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq25 0 qq17 31 rfl rfl) _ _
                                           (Tropic.spot_intro qq8 qq25 6 qq12 31 rfl rfl) qq104 qq108 (Tropic.Mag.twoMark qq8 qq9) :); have qq110 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq8 qq25 0 qq17 31 rfl rfl) _
                                           (Tropic.Mag.plus _ _ _ _ qq105 _ qq109) (@Tropic.checked qq8 qq25 _ 31 rfl rfl) :); have qq111 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq25 14 (Ej 50) 31 rfl rfl) _ _
                                           (Tropic.spot_intro qq8 qq25 6 qq12 31 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq103) qq110 :); have qq128 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                           (Tropic.spot_intro qq8 qq25 6 qq12 31 rfl rfl) _ _ (Tropic.spot_intro qq8 qq25 13 qq22 31 rfl rfl) qq125 qq13 _ (Tropic.Mag.plus _ _ _ _ qq111 _ qq126) qq127 :); (Tropic.Mag.finish _ _ qq128 :)
                                         have qq130 := Tropic.Mag.twoMark qq8 (Tropic.Mag.join qq8 qq24 qq9)
                                         have qq131 := Tropic.Mag.weak _ _ _ qq30 _ _ (Tropic.spot_intro qq8 qq25 0 qq17 31 rfl rfl) _ _ (Tropic.spot_intro qq8 qq25 3 qq16 31 rfl rfl) (Tropic.Step.cost_ub _ _ qq129) qq108 qq130
                                         have qq132 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq8 qq25 _ _ (Tropic.Mag.negUnit _ _ _ qq26)) _ qq131
                                         have qq134 := Tropic.Lin.rzPlus _ _ _ qq58 _ (@Tropic.Lin.rzTimes qq8 qq25 _ (@Tropic.Lin.rzNeg qq8 qq25 _ (@Tropic.Lin.rscale qq8 qq25 qq23 _ (Tropic.spot_intro qq8 qq25 16 qq23 31 rfl rfl) qq12 _
                                           (Tropic.spot_intro qq8 qq25 6 qq12 31 rfl rfl) 2 1 qq32)) 2)
                                         have qq135 := Tropic.Lin.rzPlus _ _ _ qq134 _ (@Tropic.Lin.rzPlus qq8 qq25 _ qq85 _ (@Tropic.Lin.radd qq8 qq25 _ _ (@Tropic.spot_intro qq8 qq25 20 _ 31 rfl rfl) qq16 _
                                           (Tropic.spot_intro qq8 qq25 3 qq16 31 rfl rfl) qq14 _ (Tropic.spot_intro qq8 qq25 2 qq14 31 rfl rfl) (@Tropic.Op.subRow qq8 qq14 qq16)))
                                         have qq136 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq23 _ qq135) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))) qq90
                                         have qq138 := Tropic.spot_intro qq8 qq25 20 (Tropic.Op.sub qq8 qq14 qq16) 31 rfl rfl
                                         have qq139 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub qq8 qq14 qq16) rfl)
                                         have qq142 := fun (qq133 : ¬Tropic.Promo qq8 true qq23 qq16) => have qq137 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq8 qq25 3 qq16 31 rfl rfl) qq133 :);
                                           have qq140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) qq137 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20)))
                                           (Tropic.Lin.ofGood _ _ _ qq23 _ _ _ qq138 qq139) :); (Tropic.Lin.finish qq8 qq25 true qq23 true (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.spot_intro qq8 qq25 16 qq23 31 rfl rfl) (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 15)) 1)
                                                                                                   (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 6)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 16)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 6)) 1)))) 2))
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.swap
                                                                                                   (Tropic.Pack.spot (Nat.pow 31 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 20)) (Tropic.Pack.spot
                                                                                                   (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20)))))
                                                                                                   (Tropic.Lin.plus _ _ _ _ _ qq136 _ qq140) 3 (@Tropic.checked qq8 qq25 _ 31 rfl rfl) (Tropic.Op.scalePos _ _ _ _ qq32) :)
                                         have qq143 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq142)
                                         have qq149 := Tropic.checked qq8 qq25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 31 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))) 31 rfl rfl
                                         have qq151 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq8 qq25 _ _ qq26) _ (@Tropic.Mag.marked qq8 qq25 _ qq24 _ (@Tropic.spot_intro qq8 qq25 21 _ 31 rfl rfl) (@Tropic.Mag.leftMark qq8 _ qq24 qq9
                                           (@Tropic.Mag.rootMark qq8 _)))
                                         have qq153 := Tropic.Lin.ofZero _ _ true qq22 _ (@Tropic.Lin.rzNeg qq8 qq25 _ (@Tropic.Lin.radd qq8 qq25 _ _ (@Tropic.spot_intro qq8 qq25 19 _ 31 rfl rfl) qq22 _
                                           (Tropic.spot_intro qq8 qq25 13 qq22 31 rfl rfl) qq24 _ (Tropic.spot_intro qq8 qq25 18 qq24 31 rfl rfl) (@Tropic.Op.subRow qq8 qq24 qq22)))
                                         have qq157 := fun (qq152 : ¬Tropic.Promo qq8 true qq22 qq24) => have qq154 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq8 qq25 18 qq24 31 rfl rfl) qq152 :);
                                           have qq155 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18))) qq154 (Tropic.Pack.spot (Nat.pow 31 19)) qq119 :);
                                           (Tropic.Lin.finish qq8 qq25 true qq22 true (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.spot_intro qq8 qq25 13 qq22 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 31 19)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 31 18))) (Tropic.Pack.spot (Nat.pow 31 19)))) (Tropic.Lin.plus _ _ _ _ _ qq153 _ qq155) 0 (@Tropic.checked qq8 qq25 _ 31 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot qq8 _ qq22)
                                           (@And.left _ _ (@Q_large _))) :)
                                         have qq158 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq157)
                                         have qq159 := Tropic.Step.cmp_link _ qq30 _ _ qq158 (Tropic.Step.cmp_z _ _ _ _ qq125)
                                         have qq160 := Tropic.Mag.weak _ _ _ qq30 _ _ (Tropic.spot_intro qq8 qq25 18 qq24 31 rfl rfl) _ _ (@Tropic.spot_intro qq8 qq25 21 _ 31 rfl rfl) (Tropic.Step.cost_lb qq8 qq24) qq159 qq130
                                         have qq161 := Tropic.Mag.plus _ _ _ _ qq160 _ (@Tropic.Mag.weak qq8 qq25 _ qq30 qq22 _ (Tropic.spot_intro qq8 qq25 13 qq22 31 rfl rfl) qq24 _ (Tropic.spot_intro qq8 qq25 18 qq24 31 rfl rfl) qq158
                                           (Tropic.Step.cmp_z _ _ _ _ qq125) qq130)
                                         have qq162 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq8 qq25 6 qq12 31 rfl rfl) _ _ (Tropic.spot_intro qq8 qq25 13 qq22 31 rfl rfl) qq125 qq13 _ (Tropic.Mag.plus _ _ _ _ qq151 _ qq161)
                                           (@Tropic.checked qq8 qq25 _ 31 rfl rfl)
                                         have qq164 := fun (qq101 : Tropic.Cmp qq8 qq30 qq16 qq23) => have qq144 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq25 3 qq16 31 rfl rfl) _ _
                                           (Tropic.spot_intro qq8 qq25 16 qq23 31 rfl rfl) qq101 (Tropic.Step.cmp_link _ qq30 _ _ qq143 qq69) qq130 :); have qq145 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq8 qq25 _ qq30 qq23 _
                                           (Tropic.spot_intro qq8 qq25 16 qq23 31 rfl rfl) _ _ qq43 qq66 qq69 qq130) _ qq144 :); have qq146 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq8 qq25 _ qq9 _ _ qq43 qq12 _
                                           (Tropic.spot_intro qq8 qq25 6 qq12 31 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ qq30 _ _ qq66 qq69) (@Tropic.Mag.rightMark qq8 _ qq24 qq9
                                           (@Tropic.Mag.rootMark qq8 _))) _ qq145 :); have qq147 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq8 qq25 0 qq17 31 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq132 _ qq146)
                                           (@Tropic.checked qq8 qq25 _ 31 rfl rfl) :); have qq148 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq25 14 (Ej 50) 31 rfl rfl) _ _ (Tropic.spot_intro qq8 qq25 6 qq12 31 rfl rfl)
                                           (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq103) qq147 :); have qq150 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq8 qq25 6 qq12 31 rfl rfl) _ _
                                           (Tropic.spot_intro qq8 qq25 14 (Ej 50) 31 rfl rfl) qq103 qq13 _ qq148 qq149 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq150 qq162) :)
                                         have qq165 := Tropic.Mag.strong _ _ qq15 _ _ _ (Tropic.spot_intro qq8 qq25 16 qq23 31 rfl rfl) _ _ (Tropic.spot_intro qq8 qq25 3 qq16 31 rfl rfl) qq164 qq69
                                         have qq167 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq8 qq25 _ qq85) _ (@Tropic.Lin.rzNeg qq8 qq25 _ (@Tropic.Lin.radd qq8 qq25 _ _ qq138 qq16 _
                                           (Tropic.spot_intro qq8 qq25 3 qq16 31 rfl rfl) qq14 _ (Tropic.spot_intro qq8 qq25 2 qq14 31 rfl rfl) (@Tropic.Op.subRow qq8 qq14 qq16)))
                                         have qq168 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq8 qq25 _ (@Tropic.Lin.rzNeg qq8 qq25 _ qq58) _ (@Tropic.Lin.rzTimes qq8 qq25 _ (@Tropic.Lin.rscale qq8 qq25 qq23 _
                                           (Tropic.spot_intro qq8 qq25 16 qq23 31 rfl rfl) qq12 _ (Tropic.spot_intro qq8 qq25 6 qq12 31 rfl rfl) 2 1 qq32) 2)) _ qq167
                                         have qq169 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq8 qq25 16 qq23 31 rfl rfl) qq164
                                         have qq170 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))) qq169 4
                                         have qq171 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq16 _ qq168) _ qq170
                                         have qq173 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq8 qq14 qq16) rfl)
                                         have qq175 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq142)
                                         have qq177 := fun (qq166 : ¬Tropic.Cmp qq8 qq30 qq16 qq18) => have qq172 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro qq8 qq25 4 qq18 31 rfl rfl) qq166 :);
                                           have qq174 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 4)) qq172 (Tropic.Pack.spot (Nat.pow 31 20)) (Tropic.Lin.ofGood _ _ _ qq16 _ _ _ qq138 qq173) :);
                                           (Tropic.Lin.finish qq8 qq25 true qq16 true (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.spot_intro qq8 qq25 3 qq16 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 6)) 2)))) (Tropic.Pack.times
                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 16)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 6)) 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))))) (Tropic.Pack.swap
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 20)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))))) (Tropic.Pack.times
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))) 4)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 20)))) (Tropic.Lin.plus _ _ _ _ _ qq171 _ qq174) 0
                                              (@Tropic.checked qq8 qq25 _ 31 rfl rfl) qq175 :)
                                         have qq178 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq25 3 qq16 31 rfl rfl) _ _ (Tropic.spot_intro qq8 qq25 4 qq18 31 rfl rfl) (Classical.byContradiction qq177)
                                           (Tropic.Step.cmp_link _ qq30 _ _ qq143 qq69) (Tropic.Mag.twoMark qq8 qq15)
                                         have qq183 := fun (qq181 : ¬Tropic.Good qq8 true false qq23) => Tropic.Op.scalePos _ _ _ _ qq32 (Tropic.Step.sign_cover _ _ qq181)
                                         have qq184 := Tropic.Lin.ofGood _ _ _ qq18 _ _ _ (Tropic.spot_intro qq8 qq25 16 qq23 31 rfl rfl) (Classical.byContradiction qq183)
                                         have qq185 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 16)) qq184 4
                                         have qq190 := fun (qq188 : Tropic.Good qq8 true false qq18) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq177) (Tropic.Step.cmp_link _ qq30 _ _ qq143 qq69)
                                           (Tropic.Step.sign_zero _ _ qq188 qq89)
                                         have qq192 := fun (qq179 : ¬Tropic.Cmp qq8 qq30 qq18 qq14) => have qq180 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq8 qq25 2 qq14 31 rfl rfl) qq179 :);
                                           have qq186 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) qq180 _ qq185 :); have qq187 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq8 qq25 _ qq18 _
                                           (Tropic.Lin.rzPlus _ _ _ qq58 _ qq86)) _ qq186 :); (Tropic.Lin.finish qq8 qq25 true qq18 false (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro qq8 qq25 4 qq18 31 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                 (Tropic.Pack.spot (Nat.pow 31 6)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                 (Tropic.Pack.spot (Nat.pow 31 16)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 6)) 1)))) 2) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))))))
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 16)) 4))) qq187 0
                                                                                                 (@Tropic.checked qq8 qq25 _ 31 rfl rfl) qq190 :)
                                         have qq193 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq177) (Tropic.Step.cmp_link _ qq30 _ _ qq143 qq69)
                                         have qq194 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq25 4 qq18 31 rfl rfl) _ _ (Tropic.spot_intro qq8 qq25 2 qq14 31 rfl rfl) (Classical.byContradiction qq192) qq193
                                           (Tropic.Mag.twoMark qq8 qq15)
                                         have qq195 := Tropic.Mag.plus _ _ _ _ qq165 _ (Tropic.Mag.plus _ _ _ _ qq178 _ qq194)
                                         have qq198 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq8 qq25 0 qq17 31 rfl rfl) _ (@Tropic.Mag.plus qq8 qq25 qq15 _ (Tropic.Mag.plus _ _ _ _ qq83 _ qq95) _
                                           (@Tropic.Mag.plus qq8 qq25 qq15 _ (@Tropic.Mag.weak qq8 qq25 qq15 qq30 qq17 _ (Tropic.spot_intro qq8 qq25 0 qq17 31 rfl rfl) qq16 _ (Tropic.spot_intro qq8 qq25 3 qq16 31 rfl rfl)
                                           (Tropic.Step.cost_ub _ _ qq129) qq108 (Tropic.Mag.twoMark qq8 qq15)) _ (Tropic.Mag.plus _ _ _ _ qq178 _ qq194))) (@Tropic.checked qq8 qq25 _ 31 rfl rfl)
                                         have qq199 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq25 14 (Ej 50) 31 rfl rfl) _ _ (Tropic.spot_intro qq8 qq25 6 qq12 31 rfl rfl) (@And.right _ _ (@EjS_cmp _))
                                           (Tropic.Step.cmp_z _ _ _ _ qq103) qq198
                                         have qq200 := Tropic.Mag.weak _ _ _ qq30 _ _ (Tropic.spot_intro qq8 qq25 13 qq22 31 rfl rfl) _ _ (Tropic.spot_intro qq8 qq25 14 (Ej 50) 31 rfl rfl) qq123 (Tropic.Step.cmp_z _ _ _ _ qq125)
                                           (Tropic.Mag.twoMark qq8 qq15)
                                         have qq201 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq8 qq25 6 qq12 31 rfl rfl) _ _ (Tropic.spot_intro qq8 qq25 13 qq22 31 rfl rfl) qq125 qq13 _
                                           (Tropic.Mag.plus _ _ _ _ qq199 _ qq200) qq127
                                         have qq213 := Tropic.Lin.ofZero _ _ true qq21 _ (@Tropic.Lin.rzPlus qq8 qq25 _ (@Tropic.Lin.radd qq8 qq25 _ _ (@Tropic.spot_intro qq8 qq25 25 _ 31 rfl rfl) qq2 _
                                           (Tropic.spot_intro qq8 qq25 9 qq2 31 rfl rfl) qq12 _ (Tropic.spot_intro qq8 qq25 6 qq12 31 rfl rfl) (@Tropic.Op.subRow qq8 qq12 qq2)) _ qq79)
                                         have qq216 := Tropic.spot_intro qq8 qq25 25 (Tropic.Op.sub qq8 qq12 qq2) 31 rfl rfl
                                         have qq217 := @Iff.mp (1 ≤ qq2) (Tropic.Good qq8 true true (Tropic.Op.sub qq8 qq12 qq2)) (Tropic.Op.leSub qq8 qq12 qq2) (And.left (@mult z f))
                                         have qq229 := Tropic.checked qq8 qq25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 31 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 31 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12)))))))) 31 rfl rfl
                                         have qq232 := fun (qq1 : ¬Scale.Mod Ceiling qq5) => have qq39 := (fun (qq37 : Tropic.Good qq8 false false qq4) => Tropic.Step.cmp_z qq8 qq14 qq5 qq12 qq1
                                           (Tropic.Step.prod_right qq8 qq2 qq4 qq5 rfl qq37) :); have qq41 := (fun (qq29 : ¬Tropic.Cmp qq8 qq30 qq4 (NF.rd (Playhouse.k z))) =>
                                           have qq35 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq28 qq29 :); have qq36 := (Tropic.Lin.plus _ _ _ _ _ qq34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))) qq35 :);
                                           (Tropic.Lin.finish qq8 qq25 false qq4 true (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.spot_intro qq8 qq25 10 qq4 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                           (Tropic.Pack.spot (Nat.pow 31 10)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 11)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11)))) qq36 1
                                           (@Tropic.checked qq8 qq25 _ 31 rfl rfl) qq39 :) :); have qq42 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq41) qq39 :); have qq74 := (Tropic.Mag.weak _ _ _ _ _ _ qq28 _ _
                                           (Tropic.spot_intro qq8 qq25 6 qq12 31 rfl rfl) (And.right (Playhouse.disc z)) qq42 qq73 :); have qq75 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq8 qq25 qq15 _
                                           (@Tropic.Mag.ofMul qq8 qq25 qq2 _ (@Tropic.spot_intro qq8 qq25 9 qq2 31 rfl rfl) qq4 _ (@Tropic.spot_intro qq8 qq25 10 qq4 31 rfl rfl) qq5 _ (@Tropic.spot_intro qq8 qq25 8 qq5 31 rfl rfl) rfl
                                           (@Tropic.Step.cmp_z qq8 qq14 qq5 qq12 qq1))) _ qq74 :); have qq76 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq25 10 qq4 31 rfl rfl) _ _ qq28 (Classical.byContradiction qq41) qq39
                                           (Tropic.Mag.twoMark qq8 qq15) :); have qq96 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq83 _ qq95) _ qq75 :); have qq99 := (fun (qq97 : Tropic.Good qq8 false false qq2) =>
                                           Tropic.Step.cmp_z qq8 qq14 qq5 qq12 qq1 (Tropic.Step.prod_left qq8 qq2 qq4 qq5 rfl qq97) :); have qq203 := (fun (qq81 : Tropic.Cmp qq8 qq30 qq2 qq23) => have qq100 := (Tropic.Mag.weak _ _ _ _ _ _
                                           (Tropic.spot_intro qq8 qq25 9 qq2 31 rfl rfl) _ _ (Tropic.spot_intro qq8 qq25 16 qq23 31 rfl rfl) qq81 qq99 (Tropic.Mag.twoMark qq8 qq15) :); have qq196 := (Tropic.Mag.plus _ _ _ _
                                           (Tropic.Mag.plus _ _ _ _ qq76 _ qq100) _ qq195 :); have qq197 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq8 qq25 6 qq12 31 rfl rfl) _ _
                                           (Tropic.spot_intro qq8 qq25 8 qq5 31 rfl rfl) qq1 qq13 _ (Tropic.Mag.plus _ _ _ _ qq96 _ qq196) (@Tropic.checked qq8 qq25 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _
                                           (Tropic.Mag.joinOut _ _ _ _ qq197 qq201) :) :); have qq204 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq8 qq25 16 qq23 31 rfl rfl) qq203 :);
                                           have qq205 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))) qq204 8 :); have qq210 := (fun (qq77 : ¬Tropic.Cmp qq8 qq30 qq2 qq21) =>
                                           have qq206 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq8 qq25 12 qq21 31 rfl rfl) qq77 :); have qq207 := (Tropic.Lin.plus _ _ _ _ _ qq205 (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 31 12))) qq206 :); have qq208 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq2 _ qq80) _ qq207 :); (Tropic.Lin.finish qq8 qq25 false qq2 true (Tropic.Pack.spot
                                           (Nat.pow 31 9)) (Tropic.spot_intro qq8 qq25 9 qq2 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 16)) 2)
                                           (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 6)) 1))) 4) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 24)) 1)
                                           (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 6)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 24)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))) 8) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 31 12))))) qq208 0 (@Tropic.checked qq8 qq25 _ 31 rfl rfl) qq99 :) :); have qq211 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq25 9 qq2 31 rfl rfl) _ _
                                           (Tropic.spot_intro qq8 qq25 12 qq21 31 rfl rfl) (Classical.byContradiction qq210) qq99 (Tropic.Mag.twoMark qq8 qq15) :); have qq222 := (fun (qq219 : Tropic.Good qq8 true false qq21) =>
                                           have qq220 := (Tropic.Step.sign_zero _ _ qq219 (@Iff.mp _ _ (@Tropic.Op.leSub qq8 qq2 _) (@And.right _ _ (@mult z f))) :); (Tropic.Step.cmp_link _ _ _ _
                                           (Classical.byContradiction qq210) qq99 qq220 :) :); have qq224 := (fun (qq212 : ¬Tropic.Cmp qq8 qq30 qq21 qq12) => have qq214 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                           (Tropic.spot_intro qq8 qq25 6 qq12 31 rfl rfl) qq212 :); have qq215 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) qq214 3 :);
                                           have qq218 := (Tropic.Lin.plus _ _ _ _ _ qq215 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 25))) (Tropic.Lin.ofGood _ _ _ qq21 _ _ _ qq216 qq217) :); (Tropic.Lin.finish qq8 qq25 true qq21 false
                                           (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.spot_intro qq8 qq25 12 qq21 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 25))
                                           (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                           (Nat.pow 31 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 6)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot
                                           (Nat.pow 31 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) 3) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 31 25))))) (Tropic.Lin.plus _ _ _ _ _ qq213 _ qq218) 0 (@Tropic.checked qq8 qq25 _ 31 rfl rfl) qq222 :) :); have qq225 := (Tropic.Step.cmp_link _ _ _ _
                                           (Classical.byContradiction qq210) qq99 :); have qq226 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq25 12 qq21 31 rfl rfl) _ _ (Tropic.spot_intro qq8 qq25 6 qq12 31 rfl rfl)
                                           (Classical.byContradiction qq224) qq225 (Tropic.Mag.twoMark qq8 qq15) :); have qq227 := (Tropic.Mag.plus _ _ _ _ qq76 _ (Tropic.Mag.plus _ _ _ _ qq211 _ qq226) :);
                                           have qq228 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq27 _ qq75) _ qq227 :); have qq230 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq8 qq25 6 qq12 31 rfl rfl) _ _
                                           (Tropic.spot_intro qq8 qq25 8 qq5 31 rfl rfl) qq1 qq13 _ qq228 qq229 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq230 qq201) :)
                                         exact Classical.byContradiction qq232)) q ?_
  have a : 0 ≤ hlog (hcard z.Pod+1 : ℝˢ) ∧
      hlog (hcard z.Pod+1 : ℝˢ) ≤ hcard z.Pod + 1 := by
    constructor <;> (first
                     | (set_option backward.isDefEq.respectTransparency false in
                        have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let qq3 : (Cash.Proof.Setup (Obj.El (fixed ℝ))) := { f := instFieldHy, o := instLinearOrderHy, h := qq2 }
                        have qq4 := @Cash.L.linkOne (Obj.El (fixed ℝ)) qq3 Cash.L.HRules.hyperLaw
                        have qq5 := @Cash.Proof.hpos (Obj.El (fixed ℝ)) qq3 (⟨1, 0, 0⟩) rfl
                        have qq6 := Cash.NSARules.nat_nonneg (hcard (Playhouse.Pod z))
                        have qq7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _))
                          (@Cash.Proof.azr _ _ _)) qq6
                        have qq8 := @Cash.Proof.normAtom (Obj.El (fixed ℝ)) qq3 (hlog (hnatCast (hcard (Playhouse.Pod z)) + 1))
                        have qq9 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) qq3 (Cash.Proof.pre (hlog (hnatCast (hcard (Playhouse.Pod z)) + 1)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have qq10 := @Cash.Proof.azl (Obj.El (fixed ℝ)) qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hlog (hnatCast (hcard (Playhouse.Pod z)) + 1)) 1 Cash.Proof.eps))
                        have qq11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El (fixed ℝ)) qq3) (Cash.Proof.normNeg _ _ _ qq8 qq9) qq10
                        have qq13 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) qq3 (Cash.Proof.pre (hlog (hnatCast (hcard (Playhouse.Pod z)) + 1)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have qq15 := fun (qq1 : ¬0 ≤ hlog (hnatCast (hcard (Playhouse.Pod z)) + 1)) => have qq12 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq11 (Cash.Proof.negLE _ _ _ qq1) :);
                          (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven _ _ _ _ _ _ (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normOne _ _) (@Cash.Proof.ajs _ _ _ _))
                             (@Cash.Proof.normAtom _ _ _)) qq4 (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.azr _ _ _) _ 1 5 2 (@Cash.L.topD _ _ _) (Cash.L.packD _ _ qq5) (Cash.L.packD _ _ qq7) (Cash.L.negD _ _ 1 qq13
                             (Cash.L.packD _ _ qq12)) rfl :)
                        exact Classical.byContradiction qq15)
                     | (set_option backward.isDefEq.respectTransparency false in
                        let qq2 := fixed ℝ
                        let qq3 : (Hy ℝ) := hnatCast (hcard (Playhouse.Pod z))
                        let qq4 := hlog (qq3 + 1)
                        have qq6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let qq7 : (Cash.Proof.Setup (Obj.El qq2)) := { f := instFieldHy, o := instLinearOrderHy, h := qq6 }
                        let qq8 := Cash.Proof.pre qq4 1 Cash.Proof.eps
                        let qq9 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq8
                        let qq10 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq3 1 Cash.Proof.eps)
                        let qq12 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 1 Cash.Proof.eps)
                        have qq13 := @Cash.L.linkOne (Obj.El qq2) qq7 Cash.L.HRules.hyperLaw
                        have qq14 := @Cash.Proof.ajs (Obj.El qq2) qq7 qq12 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                        have qq15 := @Cash.Proof.hpos (Obj.El qq2) qq7 (⟨1, 0, 0⟩) rfl
                        have qq16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El qq2) qq7) (@Cash.Proof.azl (Obj.El qq2) qq7 Cash.Proof.z)
                        have qq17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El qq2) qq7 qq3) qq16 (@Cash.Proof.azr (Obj.El qq2) qq7 qq12)
                        have qq18 := Cash.NSARules.nat_nonneg (hcard (Playhouse.Pod z))
                        have qq19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq17 qq18
                        have qq21 := fun (qq11 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq12) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven _ _ _ _ _ qq9 (@Cash.Proof.normAdd _ _ qq3 _ qq12 _ _
                          (@Cash.Proof.normAtom _ _ qq3) (@Cash.Proof.normOne _ _) (@Cash.Proof.ajs _ _ qq12 _)) (@Cash.Proof.normAtom _ _ qq4)) qq13 qq14 (@Cash.Proof.azr (Obj.El qq2) qq7 qq9) _ 1 5 _ qq11 (Cash.L.packD _ _ qq15)
                          (Cash.L.packD _ _ qq19) (@Cash.L.topD (Obj.El qq2) qq7 qq9) rfl
                        have qq22 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAdd _ _ qq3 _ qq12 _ _ (@Cash.Proof.normAtom (Obj.El qq2) qq7 qq3) (@Cash.Proof.normOne _ _) qq14) (@Cash.Proof.normAtom (Obj.El qq2) qq7 qq4)
                        have qq23 := @Cash.Proof.cLeaf (Obj.El qq2) qq7 qq8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have qq24 := Cash.Proof.left0 _ _ _ _ _ qq23 (@Cash.Proof.azl (Obj.El qq2) qq7 qq12)
                        have qq25 := @Cash.Proof.cLeaf (Obj.El qq2) qq7 qq8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have qq26 := @Cash.Proof.cLeaf (Obj.El qq2) qq7 (Cash.Proof.pre qq3 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have qq27 := Cash.Proof.both _ _ _ _ _ _ _ qq25 qq26 (@Cash.Proof.azl (Obj.El qq2) qq7 Cash.Proof.z)
                        have qq29 := fun (qq5 : Cash.L.D (Cash.Proof.node qq9 qq10) 1) => Cash.L.tangentWeak _ _ _ _ qq22 qq14 qq24 (Cash.L.refute _ _ qq21) (Cash.L.negD _ _ _ qq27 qq5)
                        have qq30 := @Cash.L.unpackD (Obj.El qq2) qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq8) qq12) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ qq27 (Cash.L.refute _ _ qq29))
                        have qq31 := @Cash.Proof.hpos (Obj.El qq2) qq7 (⟨100000000, 0, 69314718⟩) rfl
                        have qq32 := @Cash.L.linkAtom (Obj.El qq2) qq7 Cash.L.HRules.hyperLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                        have qq33 := @Cash.Proof.cLeaf (Obj.El qq2) qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have qq34 := @Cash.Proof.azr (Obj.El qq2) qq7 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                        have qq35 := Cash.L.log2Upper _ _ qq32 (Cash.Proof.left1 _ _ _ _ _ qq33 qq34)
                        have qq36 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El qq2) qq7 Cash.Proof.eps) rfl
                        have qq37 := @Cash.Proof.epsR (Obj.El qq2) qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                        have qq38 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) qq37 rfl
                        have qq39 := Cash.Proof.mulL _ _ _ _ _ _ qq36 qq38 (@Cash.Proof.aj _ _ _ _)
                        have qq40 := Cash.L.posScaleD _ _ _ 1 qq31 qq39 (Cash.L.packD _ _ qq35)
                        have qq41 := @Cash.L.unpackD (Obj.El qq2) qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                          ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq40
                        have qq42 := @Cash.Proof.hpos (Obj.El qq2) qq7 (⟨69314719, 0, 0⟩) rfl
                        have qq43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨69314719, 0, 0⟩) (⟨69314719, 0, 0⟩) (@Cash.Proof.epsL (Obj.El qq2) qq7 Cash.Proof.eps) rfl
                        have qq44 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨69314719, 0, 0⟩) (⟨0, 100000000, 0⟩) qq37 rfl
                        have qq45 := Cash.Proof.mulL _ _ _ _ _ _ qq43 qq44 (@Cash.Proof.aj _ _ _ _)
                        have qq46 := @Cash.Proof.cLeaf (Obj.El qq2) qq7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have qq47 := @Cash.Proof.cLeaf (Obj.El qq2) qq7 (Cash.Proof.pre qq3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have qq48 := Cash.Proof.both _ _ _ _ _ _ _ qq46 qq47 (@Cash.Proof.azl (Obj.El qq2) qq7 Cash.Proof.z)
                        have qq49 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ qq3 _ qq12 _ _ (@Cash.Proof.normAtom (Obj.El qq2) qq7 qq3) (@Cash.Proof.normOne _ _) qq14) qq48
                        have qq50 := @Cash.Proof.ajs (Obj.El qq2) qq7 qq9 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                        have qq51 := Cash.Proof.right0 _ _ _ _ _ qq50 (@Cash.Proof.aj _ _ _ qq10)
                        have qq52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El qq2) qq7 qq4) qq49 qq51
                        have qq54 := @Cash.Proof.cLeaf (Obj.El qq2) qq7 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have qq55 := Cash.Proof.both _ _ _ _ _ _ _ qq54 qq25 (@Cash.Proof.azl (Obj.El qq2) qq7 Cash.Proof.z)
                        have qq56 := Cash.Proof.both _ _ _ _ _ _ _ qq55 qq26 (@Cash.Proof.azl (Obj.El qq2) qq7 Cash.Proof.z)
                        have qq57 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.both _ _ _ _ _ qq9 _ _ _ qq46 qq23 (@Cash.Proof.azl (Obj.El qq2) qq7 Cash.Proof.z)) qq47 (@Cash.Proof.azl (Obj.El qq2) qq7 Cash.Proof.z)
                        have qq60 := @Cash.Proof.aLeaf (Obj.El qq2) qq7 Cash.Proof.eps (⟨69314719, 0, 0⟩) (⟨0, 1, 0⟩) (⟨69314718, 0, 0⟩) rfl
                        have qq61 := @Cash.Proof.aj (Obj.El qq2) qq7 (Cash.Proof.leaf ⟨69314718, 0, 0⟩ Cash.Proof.eps) qq9
                        have qq62 := @Cash.Proof.ajs (Obj.El qq2) qq7 (Cash.Proof.leaf ⟨0, 100000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq10
                        have qq63 := @Cash.Proof.aj (Obj.El qq2) qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨69314718, 0, 0⟩ Cash.Proof.eps) qq9) (Cash.Proof.node qq10 (Cash.Proof.leaf ⟨0, 100000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                          (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                        have qq64 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq60 qq61) qq62 qq63
                        have qq66 := @Cash.Proof.hpos (Obj.El qq2) qq7 (⟨50000000, 0, 34657358⟩) rfl
                        have qq67 := @Cash.Proof.cLeaf (Obj.El qq2) qq7 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                        have qq68 := @Cash.Proof.azl (Obj.El qq2) qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                        have qq69 := Cash.L.log2Lower _ _ qq32 (Cash.Proof.left0 _ _ _ _ _ qq67 qq68)
                        have qq70 := @Cash.Proof.cLeaf (Obj.El qq2) qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have qq71 := Cash.Proof.both _ _ _ _ _ _ _ qq67 qq70 (@Cash.Proof.azl (Obj.El qq2) qq7 Cash.Proof.z)
                        have qq72 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El qq2) qq7 Cash.Proof.eps) rfl
                        have qq73 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) qq37 rfl
                        have qq74 := Cash.Proof.mulL _ _ _ _ _ _ qq72 qq73 (@Cash.Proof.aj _ _ _ _)
                        have qq75 := Cash.L.posScaleD _ _ _ 2 qq66 qq74 (Cash.L.negD _ _ 1 qq71 (Cash.L.packD _ _ qq69))
                        have qq76 := @Cash.Proof.cLeaf (Obj.El qq2) qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                        have qq77 := Cash.Proof.both _ _ _ _ _ _ _ qq46 qq76 (@Cash.Proof.azl (Obj.El qq2) qq7 Cash.Proof.z)
                        have qq78 := @Cash.L.unpackD (Obj.El qq2) qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                          ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ qq77 qq75)
                        have qq79 := @Cash.Proof.hpos (Obj.El qq2) qq7 (⟨69314718, 0, 0⟩) rfl
                        have qq80 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨69314718, 0, 0⟩) (⟨0, 69314718, 0⟩) (@Cash.Proof.epsL (Obj.El qq2) qq7 Cash.Proof.eps) rfl
                        have qq81 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨69314718, 0, 0⟩) (⟨100000000, 0, 0⟩) qq37 rfl
                        have qq82 := Cash.Proof.mulL _ _ _ _ _ _ qq80 qq81 (@Cash.Proof.aj _ _ _ _)
                        have qq85 := fun (qq1 : ¬qq4 ≤ qq3 + 1) => have qq53 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq52 (@Cash.Proof.negLE _ _ qq4 _ qq1) :); have qq58 := (Cash.L.negD _ _ 2 qq57 (Cash.L.negD _ _ 1 qq56
                          (Cash.L.packD _ _ qq53)) :); have qq59 := (@Cash.L.unpackD (Obj.El qq2) qq7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq9) qq10) Cash.Proof.Kind.gt qq58 :);
                          have qq65 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq41 qq42 qq45) qq59 qq64 :); have qq83 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq65
                          (Cash.Proof.hmul _ _ _ _ _ qq78 qq79 qq82) (@Cash.Proof.both _ _ _ _ _ _ qq9 qq10 _ (@Cash.Proof.left0 _ _ _ qq9 _ _ qq9 (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl _ _ qq9))
                          (@Cash.Proof.left1 _ _ qq10 _ _ _ qq10 (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr _ _ qq10)) (@Cash.Proof.aj _ _ qq9 qq10)) :); have qq84 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq30 qq83
                          (@Cash.Proof.both _ _ _ qq12 qq9 qq10 _ _ _ qq23 qq47 (@Cash.Proof.azl (Obj.El qq2) qq7 Cash.Proof.z)) :); (Cash.Proof.hfalse qq84 :)
                        exact Classical.byContradiction qq85))
  unfold w
  simp only [add_div,mul_div_cancel_left₀ _ z.np.ne']
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1
   let qq2 := Scale.v Ceiling
   let qq3 := Params.overhead (Playhouse.high z)
   let qq4 : (Hy ℝ) := hnatCast (Playhouse.n z)
   let qq5 := qq3 / qq4
   have qq6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let qq7 := 2 * qq3
   let qq8 := qq7 / qq4
   let qq9 := hlog (hnatCast (hcard (Playhouse.Pod z)) + 1)
   let qq10 := qq9 / qq4
   have qq11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   let qq12 := qq5 + (t + qq8 + qq10 + Playhouse.fader z / qq4 + 10 / qq4)
   have qq13 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
   have qq14 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq15 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq14 }
   let qq16 := Tropic.Step.one qq15
   have qq17 := @Iff.mp _ (¬Tropic.Cmp qq15 (Q 300000000) (Q 400000000) qq16) (@Iff.refl _) (Q_gap qq13)
   have qq18 := Tropic.Step.cmp_link qq15 (Scale.v (Playhouse.high z).h) (Q 400000000) qq16 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq17)
   let qq19 := Ej 14
   let qq20 := Tropic.Mag.join qq15 (Tropic.Mag.join qq15 (Q 510000001) qq2) qq19
   let qq21 := Q 700000000
   let qq22 := Tropic.Op.inv qq15 qq4
   let qq23 := qq12 - t
   let qq24 := Playhouse.fader z ^ 6
   let qq25 : (Tropic.Basis qq15) := { base := 205, env := Tropic.fork qq15 16 (Tropic.fork qq15 7 (Tropic.fork qq15 3 (Tropic.fork qq15 1 (Tropic.fork qq15 0 (fun h => qq16) fun h => qq21) (Tropic.fork qq15 2 (fun h => qq4) fun h => qq22))
                                         (Tropic.fork qq15 5 (Tropic.fork qq15 4 (fun h => qq9) fun h => qq10) (Tropic.fork qq15 6 (fun h => qq23) fun h => hnatCast (Playhouse.high z).T))) (Tropic.fork qq15 11 (Tropic.fork qq15 9
                                         (Tropic.fork qq15 8 (fun h => hnatCast (Playhouse.high z).T ^ 4) fun h => Tropic.Step.cost qq15 qq19) (Tropic.fork qq15 10 (fun h => qq19) fun h => Q 510000001)) (Tropic.fork qq15 13
                                         (Tropic.fork qq15 12 (fun h => Tropic.Step.cost qq15 (Q 510000001)) fun h => t) (Tropic.fork qq15 14 (fun h => qq8) (Tropic.fork qq15 15 (fun h => t + qq8) fun h => t + qq8 + qq10)))))
                                         (Tropic.fork qq15 24 (Tropic.fork qq15 20 (Tropic.fork qq15 18 (Tropic.fork qq15 17 (fun h => Playhouse.fader z / qq4) fun h => t + qq8 + qq10 + Playhouse.fader z / qq4) (Tropic.fork qq15 19
     (fun h => 10 / qq4) fun h => t + qq8 + qq10 + Playhouse.fader z / qq4 + 10 / qq4)) (Tropic.fork qq15 22 (Tropic.fork qq15 21 (fun h => qq5) fun h => qq12) (Tropic.fork qq15 23 (fun h => qq3) fun h => qq7))) (Tropic.fork qq15 28
     (Tropic.fork qq15 26 (Tropic.fork qq15 25 (fun h => qq24 / qq4) fun h => Playhouse.fader z) (Tropic.fork qq15 27 (fun h => qq24) fun h => Tropic.Op.sub qq15 qq16 (Playhouse.fader z))) (Tropic.fork qq15 30 (Tropic.fork qq15 29 (fun h =>
     Tropic.Op.sub qq15 (hnatCast (Playhouse.high z).T) qq21) fun h => hnatCast (hcard (Playhouse.Pod z))) (Tropic.fork qq15 31 (fun h => hnatCast (hcard (Playhouse.Pod z)) + 1) (Tropic.fork qq15 32 (fun h => Tropic.Op.sub qq15 qq9
     (hnatCast (hcard (Playhouse.Pod z)) + 1)) fun h => Tropic.Op.sub qq15 (hnatCast (hcard (Playhouse.Pod z))) qq19))))) }
   have qq26 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq15 qq25 0 qq16 205 rfl rfl)
   have qq27 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ qq20 _ qq26) 5
   have qq28 := @Iff.mp _ (¬Tropic.Cmp qq15 qq2 qq4 (hnatCast (Playhouse.high z).T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds _))
   have qq29 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq15 qq25 2 qq4 205 rfl rfl) _ _ (Tropic.spot_intro qq15 qq25 3 qq22 205 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ qq28)
   have qq30 := Tropic.Mag.ofUnit _ _ qq20 _ (Tropic.Mag.negUnit _ _ _ qq29)
   let qq32 := Tropic.Step.two qq15
   have qq33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq15 qq25 t _ (@Tropic.spot_intro qq15 qq25 13 t 205 rfl rfl) qq8 _ (@Tropic.spot_intro qq15 qq25 14 qq8 205 rfl rfl) _ _ (@Tropic.spot_intro qq15 qq25 15 _ 205 rfl rfl) rfl) _
     (@Tropic.Lin.rzPlus qq15 qq25 _ (@Tropic.Lin.radd qq15 qq25 _ _ (@Tropic.spot_intro qq15 qq25 15 _ 205 rfl rfl) qq10 _ (Tropic.spot_intro qq15 qq25 5 qq10 205 rfl rfl) _ _ (@Tropic.spot_intro qq15 qq25 16 _ 205 rfl rfl) rfl) _
     (@Tropic.Lin.radd qq15 qq25 _ _ (@Tropic.spot_intro qq15 qq25 16 _ 205 rfl rfl) _ _ (@Tropic.spot_intro qq15 qq25 17 _ 205 rfl rfl) _ _ (@Tropic.spot_intro qq15 qq25 18 _ 205 rfl rfl) rfl))
   have qq34 := Tropic.spot_intro qq15 qq25 19 (10 / qq4) 205 rfl rfl
   have qq35 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.divRow qq15 10 qq4) (Tropic.Op.castRow qq15 10)
   have qq36 := Tropic.Lin.rscale _ _ _ _ qq34 _ _ (Tropic.spot_intro qq15 qq25 3 qq22 205 rfl rfl) _ _ qq35
   have qq37 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq36) _ (@Tropic.Lin.radd qq15 qq25 _ _ (@Tropic.spot_intro qq15 qq25 18 _ 205 rfl rfl) _ _ qq34 _ _ (@Tropic.spot_intro qq15 qq25 20 _ 205 rfl rfl) rfl)
   have qq38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq15 qq25 qq5 _ (@Tropic.spot_intro qq15 qq25 21 qq5 205 rfl rfl) _ _ (@Tropic.spot_intro qq15 qq25 20 _ 205 rfl rfl) qq12 _ (@Tropic.spot_intro qq15 qq25 22 qq12 205 rfl rfl) rfl) _
     (@Tropic.Lin.rzNeg qq15 qq25 _ (@Tropic.Lin.radd qq15 qq25 qq23 _ (Tropic.spot_intro qq15 qq25 6 qq23 205 rfl rfl) t _ (@Tropic.spot_intro qq15 qq25 13 t 205 rfl rfl) qq12 _ (@Tropic.spot_intro qq15 qq25 22 qq12 205 rfl rfl)
     (@Tropic.Op.subRow qq15 qq12 t)))
   have qq39 := Tropic.Lin.rzPlus _ _ _ qq33 _ (Tropic.Lin.rzPlus _ _ _ qq37 _ qq38)
   have qq42 := @Iff.mp _ (¬Tropic.Cmp qq15 qq2 (hnatCast (Playhouse.high z).T) qq16) (@Iff.refl _) (@And.left _ _ (@Settings.bounds _))
   have qq44 := fun (qq41 : (Tropic.Good qq15 false false (hnatCast (Playhouse.high z).T ^ 4) :)) => have qq43 := (@Iff.mp (Tropic.Good qq15 false false (hnatCast (Playhouse.high z).T ^ 4) :) (Tropic.Good qq15 false false (hnatCast
     (Playhouse.high z).T)) (@Tropic.Step.pow_zero_link qq15 _ _ 3 rfl) qq41 :); (Tropic.Step.cmp_z _ _ _ _ qq42 qq43 :)
   have qq45 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ qq2 _ qq26) 5
   have qq50 := Tropic.Mag.ofUnit _ _ qq2 _ (@Tropic.Mag.negUnit qq15 qq25 _ (@Tropic.Mag.ofPow qq15 qq25 _ _ (@Tropic.spot_intro qq15 qq25 7 _ 205 rfl rfl) _ _ (@Tropic.spot_intro qq15 qq25 8 _ 205 rfl rfl) 4 rfl
     (@Tropic.Step.cmp_z qq15 qq2 _ qq16 qq42)))
   have qq61 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ qq2 _ qq26) 4
   have qq62 := Tropic.Mag.plus _ _ _ _ qq61 _ (@Tropic.Mag.ofUnit qq15 qq25 qq2 _ (Tropic.Mag.negUnit _ _ _ qq29))
   have qq63 := And.right (@And.right _ _ (@And.right _ _ (@Playhouse.upper z)))
   have qq80 := Tropic.Op.scaleMul qq15 2 qq3 qq7 1 2 rfl (Tropic.Op.castRow qq15 2)
   have qq81 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq15 qq25 24 qq7 205 rfl rfl) _ _ (Tropic.spot_intro qq15 qq25 23 qq3 205 rfl rfl) _ _ qq80
   have qq82 := Tropic.Lin.ofZero _ _ false qq7 _ (Tropic.Lin.rzNeg _ _ _ qq81)
   have qq99 := Tropic.spot_intro qq15 qq25 17 (Playhouse.fader z / qq4) 205 rfl rfl
   have qq103 := Tropic.spot_intro qq15 qq25 26 (Playhouse.fader z) 205 rfl rfl
   have qq104 := Tropic.spot_intro qq15 qq25 28 (Tropic.Op.sub qq15 qq16 (Playhouse.fader z)) 205 rfl rfl
   have qq105 := @Iff.mp (1 ≤ Playhouse.fader z) (Tropic.Good qq15 true true (Tropic.Op.sub qq15 qq16 (Playhouse.fader z))) (Tropic.Op.leSub qq15 qq16 (Playhouse.fader z)) (@And.left _ _ (@Playhouse.wax z qqi1))
   have qq109 := fun (qq102 : ¬Tropic.Promo qq15 true qq16 (Playhouse.fader z)) => have qq106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 26))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq103 qq102)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 28))) (Tropic.Lin.ofGood _ _ _ qq16 _ _ _ qq104 qq105) :); have qq107 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq15 qq25 _ qq16 _ (@Tropic.Lin.radd qq15 qq25 _ _
     (@Tropic.spot_intro qq15 qq25 28 _ 205 rfl rfl) _ _ (@Tropic.spot_intro qq15 qq25 26 _ 205 rfl rfl) qq16 _ (Tropic.spot_intro qq15 qq25 0 qq16 205 rfl rfl) (@Tropic.Op.subRow qq15 qq16 _))) _ qq106 :);
     (Tropic.Lin.finish qq15 qq25 true qq16 true (Tropic.Pack.spot (Nat.pow 205 0)) (Tropic.spot_intro qq15 qq25 0 qq16 205 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 205 28)) (Tropic.Pack.spot
        (Nat.pow 205 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 28))))) qq107 0
        (@Tropic.checked qq15 qq25 _ 205 rfl rfl) (Tropic.Step.pos_one qq15) :)
   have qq110 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq109)
   have qq112 := fun (qq101 : Tropic.Good qq15 false false qq24) => Tropic.Step.cmp_link _ qq32 _ _ qq110 qq18 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link qq15 _ qq24 5 rfl) qq101)
   have qq115 := fun (qq113 : Tropic.Good qq15 false false qq22) => Tropic.Step.cmp_z _ _ _ _ qq28 (@Iff.mp _ _ (@Tropic.Step.inv_good qq15 qq4 qq22 rfl _ _) qq113)
   have qq116 := Tropic.Step.prod_nz qq15 qq24 qq22 (qq24 / qq4) (Tropic.Op.divRow qq15 qq24 qq4) qq112 qq115
   have qq117 := Tropic.Step.prod_nz qq15 (Playhouse.fader z) qq22 (Playhouse.fader z / qq4) (Tropic.Op.divRow qq15 (Playhouse.fader z) qq4) (Tropic.Step.cmp_link _ qq32 _ _ qq110 qq18) qq115
   have qq118 := Tropic.Mag.ofMul _ _ _ _ qq103 _ _ (Tropic.spot_intro qq15 qq25 3 qq22 205 rfl rfl) _ _ qq99 (Tropic.Op.divRow qq15 (Playhouse.fader z) qq4) qq117
   have qq119 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ qq2 _ qq118) 6
   have qq120 := Tropic.Mag.ofUnit _ _ qq2 _ (@Tropic.Mag.negUnit qq15 qq25 _ (@Tropic.Mag.ofPow qq15 qq25 _ _ qq103 qq24 _ (@Tropic.spot_intro qq15 qq25 27 qq24 205 rfl rfl) 6 rfl (Tropic.Step.cmp_link _ qq32 _ _ qq110 qq18)))
   have qq122 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ qq2 _ qq26) 25
   have qq123 := Tropic.Mag.plus _ _ _ _ qq122 _ (@Tropic.Mag.times qq15 qq25 qq2 _ (@Tropic.Mag.ofUnit qq15 qq25 qq2 _ (Tropic.Mag.negUnit _ _ _ qq29)) 5)
   have qq125 := Tropic.Mag.ofUnit _ _ qq2 _ (@Tropic.Mag.negUnit qq15 qq25 _ (@Tropic.Mag.ofMul qq15 qq25 qq24 _ (@Tropic.spot_intro qq15 qq25 27 qq24 205 rfl rfl) qq22 _ (Tropic.spot_intro qq15 qq25 3 qq22 205 rfl rfl) _ _
     (@Tropic.spot_intro qq15 qq25 25 _ 205 rfl rfl) (Tropic.Op.divRow qq15 qq24 qq4) qq116))
   have qq126 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq15 qq25 qq2 _ qq50 5) _ (@Tropic.Mag.times qq15 qq25 qq2 _ (@Tropic.Mag.strong qq15 qq25 qq2 qq2 _ _ (@Tropic.spot_intro qq15 qq25 8 _ 205 rfl rfl) qq4 _
     (Tropic.spot_intro qq15 qq25 2 qq4 205 rfl rfl) qq28 qq44) 5)
   have qq127 := @Nat.le_of_ble_eq_true (Nat.succ 510000001) 700000000 rfl
   have qq128 := @Iff.mp _ (¬Tropic.Cmp qq15 (Q 510000001) qq21 qq16) (@Iff.refl _) (Q_gap qq127)
   have qq129 := Tropic.Mag.strong _ _ qq2 _ _ _ (Tropic.spot_intro qq15 qq25 0 qq16 205 rfl rfl) _ _ (Tropic.spot_intro qq15 qq25 1 qq21 205 rfl rfl) qq128 qq18
   have qq130 := Tropic.spot_intro qq15 qq25 7 (hnatCast (Playhouse.high z).T) 205 rfl rfl
   have qq132 := Tropic.Lin.ofZero _ _ true qq21 _ (@Tropic.Lin.rzNeg qq15 qq25 _ (@Tropic.Lin.radd qq15 qq25 _ _ (@Tropic.spot_intro qq15 qq25 29 _ 205 rfl rfl) qq21 _ (Tropic.spot_intro qq15 qq25 1 qq21 205 rfl rfl) _ _ qq130
     (@Tropic.Op.subRow qq15 _ qq21)))
   have qq134 := Tropic.spot_intro qq15 qq25 29 (Tropic.Op.sub qq15 (hnatCast (Playhouse.high z).T) qq21) 205 rfl rfl
   have qq135 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq15 _ qq21) (@QN_cast _))
   have qq138 := fun (qq131 : ¬Tropic.Cmp qq15 qq32 qq21 (hnatCast (Playhouse.high z).T)) => have qq133 := (Tropic.Lin.ofSmall _ _ true _ true _ _ qq130 qq131 :); have qq136 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 205 7))) qq133 (Tropic.Pack.spot (Nat.pow 205 29)) (Tropic.Lin.ofGood _ _ _ qq21 _ _ _ qq134 qq135) :);
     (Tropic.Lin.finish qq15 qq25 true qq21 true (Tropic.Pack.spot (Nat.pow 205 1)) (Tropic.spot_intro qq15 qq25 1 qq21 205 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 205 29))
        (Tropic.Pack.spot (Nat.pow 205 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 7))) (Tropic.Pack.spot (Nat.pow 205 29))))
        (Tropic.Lin.plus _ _ _ _ _ qq132 _ qq136) 0 (@Tropic.checked qq15 qq25 _ 205 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot qq15 _ qq21) (@And.left _ _ (@Q_large _))) :)
   have qq139 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq15 qq25 1 qq21 205 rfl rfl) _ _ qq130 (Classical.byContradiction qq138) (Tropic.Step.cmp_z _ _ _ _ qq128) (Tropic.Mag.twoMark qq15 qq2)
   have qq153 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark qq15 qq20 _ qq19 (@Tropic.Mag.rootMark qq15 qq20))
   have qq155 := Tropic.Mag.ofUnit _ _ qq20 _ (@Tropic.Mag.negUnit qq15 qq25 _ (@Tropic.Mag.ofPow qq15 qq25 _ _ qq130 _ _ (@Tropic.spot_intro qq15 qq25 8 _ 205 rfl rfl) 4 rfl (@Tropic.Step.cmp_z qq15 qq2 _ qq16 qq42)))
   have qq156 := Tropic.Mag.plus _ _ _ _ qq155 _ (@Tropic.Mag.strong qq15 qq25 qq20 qq2 _ _ (@Tropic.spot_intro qq15 qq25 8 _ 205 rfl rfl) qq4 _ (Tropic.spot_intro qq15 qq25 2 qq4 205 rfl rfl) qq28 qq44)
   have qq158 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq15 qq25 9 _ 205 rfl rfl) (@Tropic.Mag.rightMark qq15 qq20 _ qq19 (@Tropic.Mag.rootMark qq15 qq20))
   have qq159 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 14 rfl)
   have qq160 := @Iff.mp _ (¬Tropic.Cmp qq15 (Ej 0) qq19 qq16) (@Iff.refl _) qq159
   have qq161 := Tropic.Mag.weak _ _ _ qq32 _ _ (Tropic.spot_intro qq15 qq25 10 qq19 205 rfl rfl) _ _ (@Tropic.spot_intro qq15 qq25 9 _ 205 rfl rfl) (Tropic.Step.cost_lb qq15 qq19) (Tropic.Step.cmp_z _ _ _ _ qq160)
     (Tropic.Mag.twoMark qq15 qq20)
   have qq162 := Tropic.Mag.plus _ _ _ _ qq161 _ (@Tropic.Mag.times qq15 qq25 qq20 _ (@Tropic.Mag.strong qq15 qq25 qq20 _ qq16 _ (Tropic.spot_intro qq15 qq25 0 qq16 205 rfl rfl) qq21 _
     (Tropic.spot_intro qq15 qq25 1 qq21 205 rfl rfl) qq128 qq18) 3)
   have qq166 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq15 qq25 _ _ (@Tropic.spot_intro qq15 qq25 30 _ 205 rfl rfl) qq16 _ (Tropic.spot_intro qq15 qq25 0 qq16 205 rfl rfl) _ _ (@Tropic.spot_intro qq15 qq25 31 _ 205 rfl rfl) rfl) _
     (@Tropic.Lin.rzPlus qq15 qq25 _ (@Tropic.Lin.radd qq15 qq25 _ _ (@Tropic.spot_intro qq15 qq25 32 _ 205 rfl rfl) _ _ (@Tropic.spot_intro qq15 qq25 31 _ 205 rfl rfl) qq9 _ (Tropic.spot_intro qq15 qq25 4 qq9 205 rfl rfl)
     (@Tropic.Op.subRow qq15 qq9 _)) _ (@Tropic.Lin.radd qq15 qq25 _ _ (@Tropic.spot_intro qq15 qq25 33 _ 205 rfl rfl) qq19 _ (Tropic.spot_intro qq15 qq25 10 qq19 205 rfl rfl) _ _ (@Tropic.spot_intro qq15 qq25 30 _ 205 rfl rfl)
     (@Tropic.Op.subRow qq15 _ qq19)))
   have qq182 := Tropic.spot_intro qq15 qq25 11 (Q 510000001) 205 rfl rfl
   have qq183 := @Iff.mp _ (¬Tropic.Cmp qq15 qq19 (Q 510000001) qq16) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Ej_trigger _)))
   have qq184 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark qq15 qq20 _ qq19 (@Tropic.Mag.rootMark qq15 qq20))
   have qq185 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq15 qq25 12 _ 205 rfl rfl) qq184
   have qq186 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 510000001 rfl
   have qq187 := @Iff.mp _ (¬Tropic.Cmp qq15 (Q 510000000) (Q 510000001) qq16) (@Iff.refl _) (Q_gap qq186)
   have qq188 := Tropic.Mag.weak _ _ _ qq32 _ _ qq182 _ _ (@Tropic.spot_intro qq15 qq25 12 _ 205 rfl rfl) (Tropic.Step.cost_lb qq15 (Q 510000001)) (Tropic.Step.cmp_z _ _ _ _ qq187) (Tropic.Mag.twoMark qq15 qq20)
   have qq189 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq20 _ qq26) _ (Tropic.Mag.plus _ _ _ _ qq185 _ qq188)
   have qq190 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq15 qq25 0 qq16 205 rfl rfl) _ _ qq182 qq183 qq18 _ qq189 (@Tropic.checked qq15 qq25 _ 205 rfl rfl)
   have qq194 := Tropic.spot_intro qq15 qq25 33 (Tropic.Op.sub qq15 (hnatCast (hcard (Playhouse.Pod z))) qq19) 205 rfl rfl
   have qq195 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub qq15 _ qq19) (@Playhouse.pods z))
   have qq197 := Tropic.spot_intro qq15 qq25 32 (Tropic.Op.sub qq15 qq9 (hnatCast (hcard (Playhouse.Pod z)) + 1)) 205 rfl rfl
   have qq198 := @Iff.mp _ (Tropic.Good qq15 true true (Tropic.Op.sub qq15 qq9 (hnatCast (hcard (Playhouse.Pod z)) + 1))) (@Tropic.Op.leSub qq15 qq9 _) (@And.right _ _ a)
   have qq213 := Tropic.checked qq15 qq25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 205 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 205 0)) 5) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 205 2)) (Tropic.Pack.spot (Nat.pow 205 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 205 4))
     (Tropic.Pack.spot (Nat.pow 205 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 205 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 0))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 205 7)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 8))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 205 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 9))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 205 9))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 10)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 205 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 0)))) 3))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 205 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 1)))) 4) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 205 10)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 205 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 205 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 6))))))))) 205 rfl rfl
   have qq215 := Tropic.Mag.plus _ _ _ _ qq158 _ (@Tropic.Mag.plus qq15 qq25 qq20 _ qq161 _ (@Tropic.Mag.times qq15 qq25 qq20 _ (@Tropic.Mag.strong qq15 qq25 qq20 _ qq16 _ (Tropic.spot_intro qq15 qq25 0 qq16 205 rfl rfl) qq21 _
     (Tropic.spot_intro qq15 qq25 1 qq21 205 rfl rfl) qq128 qq18) 4))
   have qq219 := fun (qq1 : ¬AlmostEq qq2 qq12 t) => have qq47 := (fun (qq46 : ¬Tropic.Cmp qq15 qq2 qq16 qq23) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq46) :); have qq48 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq15 qq25 0 qq16 205 rfl rfl) _ _ (Tropic.spot_intro qq15 qq25 6 qq23 205 rfl rfl) (Classical.byContradiction qq47) qq18 (Tropic.Mag.rootMark qq15 qq2) :); have qq49 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit qq15 qq25 qq2 _ (Tropic.Mag.negUnit _ _ _ qq29)) _ qq48 :); have qq51 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq47) qq18 :); have qq56 := (fun (qq40 : Tropic.Cmp qq15 qq32 qq23 qq22) =>
     have qq52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq15 qq25 6 qq23 205 rfl rfl) _ _ (Tropic.spot_intro qq15 qq25 3 qq22 205 rfl rfl) qq40 qq51 (Tropic.Mag.twoMark qq15 qq2) :); have qq53 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times qq15 qq25 qq2 _ (@Tropic.Mag.strong qq15 qq25 qq2 qq2 qq16 _ (Tropic.spot_intro qq15 qq25 0 qq16 205 rfl rfl) _ _ (@Tropic.spot_intro qq15 qq25 7 _ 205 rfl rfl) qq42 qq18) 4) _ qq52 :);
     have qq54 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq45 _ qq49) _ (Tropic.Mag.plus _ _ _ _ qq50 _ qq53) :); have qq55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq15 qq25 8 _ 205 rfl rfl) _ _
     (Tropic.spot_intro qq15 qq25 2 qq4 205 rfl rfl) qq28 qq44 _ qq54 (@Tropic.checked qq15 qq25 _ 205 rfl rfl) :); (Tropic.Mag.finish _ _ qq55 :) :); have qq57 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro qq15 qq25 3 qq22 205 rfl rfl) qq56 :); have qq58 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 3))) qq57 10 :); have qq73 := (fun (qq59 : Tropic.Cmp qq15 qq32 qq23 qq5) =>
     have qq60 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq15 qq25 qq2 _ (@Tropic.Mag.ofMul qq15 qq25 qq3 _ (@Tropic.spot_intro qq15 qq25 23 qq3 205 rfl rfl) qq22 _ (Tropic.spot_intro qq15 qq25 3 qq22 205 rfl rfl) qq5 _
     (Tropic.spot_intro qq15 qq25 21 qq5 205 rfl rfl) (@Tropic.Op.divRow qq15 qq3 qq4) (@Tropic.Step.cmp_link qq15 qq32 qq23 qq5 qq59 qq51))) _ qq48 :); have qq66 := (fun (qq64 : Tropic.Good qq15 false false qq3) =>
     have qq65 := (Tropic.Step.prod_left qq15 qq3 qq22 qq5 (Tropic.Op.divRow qq15 qq3 qq4) qq64 :); (Tropic.Step.cmp_link _ _ _ _ qq59 qq51 qq65 :) :); have qq67 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq15 qq25 23 qq3 205 rfl rfl) _ _ (Tropic.spot_intro qq15 qq25 0 qq16 205 rfl rfl) qq63 qq66 (Tropic.Mag.rootMark qq15 qq2) :); have qq68 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq15 qq25 6 qq23 205 rfl rfl) _ _ (Tropic.spot_intro qq15 qq25 21 qq5 205 rfl rfl) qq59 qq51 (Tropic.Mag.twoMark qq15 qq2) :); have qq69 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq15 qq25 qq2 _
     (@Tropic.Mag.strong qq15 qq25 qq2 qq2 qq16 _ (Tropic.spot_intro qq15 qq25 0 qq16 205 rfl rfl) _ _ (@Tropic.spot_intro qq15 qq25 7 _ 205 rfl rfl) qq42 qq18) 4) _ qq68 :); have qq70 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ qq67 _ qq50) _ qq69 :); have qq71 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq62 _ qq60) _ qq70 :); have qq72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq15 qq25 8 _ 205 rfl rfl) _ _
     (Tropic.spot_intro qq15 qq25 2 qq4 205 rfl rfl) qq28 qq44 _ qq71 (@Tropic.checked qq15 qq25 _ 205 rfl rfl) :); (Tropic.Mag.finish _ _ qq72 :) :); have qq74 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro qq15 qq25 21 qq5 205 rfl rfl) qq73 :); have qq75 := (Tropic.Lin.plus _ _ _ _ _ qq58 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 21))) qq74 :); have qq76 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ false qq23 _ qq39) _ qq75 :); have qq96 := (fun (qq77 : Tropic.Cmp qq15 qq32 qq23 qq8) => have qq78 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq15 qq25 qq2 _ (@Tropic.Mag.ofMul qq15 qq25 qq7 _
     (@Tropic.spot_intro qq15 qq25 24 qq7 205 rfl rfl) qq22 _ (Tropic.spot_intro qq15 qq25 3 qq22 205 rfl rfl) qq8 _ (Tropic.spot_intro qq15 qq25 14 qq8 205 rfl rfl) (@Tropic.Op.divRow qq15 qq7 qq4)
     (@Tropic.Step.cmp_link qq15 qq32 qq23 qq8 qq77 qq51))) _ qq48 :); have qq87 := (fun (qq85 : Tropic.Good qq15 false false qq7) => have qq86 := (Tropic.Step.prod_left qq15 qq7 qq22 qq8 (Tropic.Op.divRow qq15 qq7 qq4) qq85 :);
     (Tropic.Step.cmp_link _ _ _ _ qq77 qq51 qq86 :) :); have qq89 := (fun (qq79 : ¬Tropic.Cmp qq15 qq32 qq7 qq3) => have qq83 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq15 qq25 23 qq3 205 rfl rfl) qq79 :);
     have qq84 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 23))) qq83 2 :); (Tropic.Lin.finish qq15 qq25 false qq7 true (Tropic.Pack.spot (Nat.pow 205 24)) (Tropic.spot_intro qq15 qq25 24 qq7 205 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 205 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 205 23)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 205 23))) 2)) (Tropic.Lin.plus _ _ _ _ _ qq82 _ qq84) 0 (@Tropic.checked qq15 qq25 _ 205 rfl rfl) qq87 :) :); have qq90 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq89) qq87 :);
     have qq91 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq15 qq25 23 qq3 205 rfl rfl) _ _ (Tropic.spot_intro qq15 qq25 0 qq16 205 rfl rfl) qq63 qq90 (Tropic.Mag.rootMark qq15 qq2) :); have qq92 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times qq15 qq25 qq2 _ (@Tropic.Mag.strong qq15 qq25 qq2 qq2 qq16 _ (Tropic.spot_intro qq15 qq25 0 qq16 205 rfl rfl) _ _ (@Tropic.spot_intro qq15 qq25 7 _ 205 rfl rfl) qq42 qq18) 4) _ (@Tropic.Mag.plus qq15 qq25 qq2 _
     (@Tropic.Mag.weak qq15 qq25 qq2 qq32 qq23 _ (Tropic.spot_intro qq15 qq25 6 qq23 205 rfl rfl) qq8 _ (Tropic.spot_intro qq15 qq25 14 qq8 205 rfl rfl) qq77 qq51 (Tropic.Mag.twoMark qq15 qq2)) _ (@Tropic.Mag.weak qq15 qq25 qq2 qq32 qq7 _
     (Tropic.spot_intro qq15 qq25 24 qq7 205 rfl rfl) qq3 _ (Tropic.spot_intro qq15 qq25 23 qq3 205 rfl rfl) (Classical.byContradiction qq89) qq87 (Tropic.Mag.twoMark qq15 qq2))) :); have qq93 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ qq91 _ qq50) _ qq92 :); have qq94 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq62 _ qq78) _ qq93 :); have qq95 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq15 qq25 8 _ 205 rfl rfl) _ _
     (Tropic.spot_intro qq15 qq25 2 qq4 205 rfl rfl) qq28 qq44 _ qq94 (@Tropic.checked qq15 qq25 _ 205 rfl rfl) :); (Tropic.Mag.finish _ _ qq95 :) :); have qq97 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro qq15 qq25 14 qq8 205 rfl rfl) qq96 :); have qq121 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq15 qq25 qq2 _ qq48 6) _ qq120 :); have qq124 := (Tropic.Mag.plus _ _ _ _ qq123 _
     (Tropic.Mag.plus _ _ _ _ qq119 _ qq121) :); have qq144 := (fun (qq100 : Tropic.Cmp qq15 qq32 qq23 (Playhouse.fader z / qq4)) => have qq140 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq139 20) _
     (@Tropic.Mag.times qq15 qq25 qq2 _ (@Tropic.Mag.weak qq15 qq25 qq2 qq32 qq23 _ (Tropic.spot_intro qq15 qq25 6 qq23 205 rfl rfl) _ _ qq99 qq100 qq51 (Tropic.Mag.twoMark qq15 qq2)) 6) :); have qq141 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.times _ _ _ _ qq129 20) _ qq140 :); have qq142 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq125 _ qq126) _ qq141 :); have qq143 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro qq15 qq25 25 _ 205 rfl rfl) _ _ (Tropic.spot_intro qq15 qq25 0 qq16 205 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Playhouse.wax z qqi1))) qq116 _ (Tropic.Mag.plus _ _ _ _ qq124 _ qq142)
     (@Tropic.checked qq15 qq25 _ 205 rfl rfl) :); (Tropic.Mag.finish _ _ qq143 :) :); have qq145 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq99 qq144 :); have qq149 := (fun (qq31 : ¬Tropic.Cmp qq15 qq32 qq23 qq10) =>
     have qq98 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq15 qq25 5 qq10 205 rfl rfl) qq31 :); have qq146 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 5))) qq98 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 205 17))) qq145 :); have qq147 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 14))) qq97 _ qq146 :); (Tropic.Lin.finish qq15 qq25 false qq23 true (Tropic.Pack.spot
     (Nat.pow 205 6)) (Tropic.spot_intro qq15 qq25 6 qq23 205 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 205 13)) (Tropic.Pack.spot
     (Nat.pow 205 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 205 15)) (Tropic.Pack.spot (Nat.pow 205 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 205 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 205 16)) (Tropic.Pack.spot (Nat.pow 205 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 18)))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 205 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 205 3)) 10)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 205 18)) (Tropic.Pack.spot (Nat.pow 205 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 205 21))
     (Tropic.Pack.spot (Nat.pow 205 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 205 6)) (Tropic.Pack.spot (Nat.pow 205 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 22)))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 3))) 10) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 21))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 17)))))) (Tropic.Lin.plus _ _ _ _ _ qq76 _ qq147) 0
     (@Tropic.checked qq15 qq25 _ 205 rfl rfl) qq51 :) :); have qq150 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq149) qq51 :); have qq151 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq15 qq25 4 qq9 205 rfl rfl) _ _
     (Tropic.spot_intro qq15 qq25 3 qq22 205 rfl rfl) _ _ (Tropic.spot_intro qq15 qq25 5 qq10 205 rfl rfl) (Tropic.Op.divRow qq15 qq9 qq4) qq150 :); have qq152 := (Tropic.Mag.plus _ _ _ _ qq30 _ (Tropic.Mag.ofUnit _ _ qq20 _ qq151) :);
     have qq154 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq15 qq25 0 qq16 205 rfl rfl) _ _ (Tropic.spot_intro qq15 qq25 6 qq23 205 rfl rfl) (Classical.byContradiction qq47) qq18 qq153 :); have qq157 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ qq27 _ qq152) _ (Tropic.Mag.plus _ _ _ _ qq154 _ qq156) :); have qq173 := (fun (qq170 : Tropic.Good qq15 false false qq9) => have qq171 := (Tropic.Step.prod_left qq15 qq9 qq22 qq10
     (Tropic.Op.divRow qq15 qq9 qq4) qq170 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq149) qq51 qq171 :) :); have qq175 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq15 qq25 6 qq23 205 rfl rfl) _ _
     (Tropic.spot_intro qq15 qq25 5 qq10 205 rfl rfl) (Classical.byContradiction qq149) qq51 (Tropic.Mag.twoMark qq15 qq20) :); have qq192 := (fun (qq169 : Tropic.Cmp qq15 qq32 qq9 qq19) => have qq174 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq15 qq25 4 qq9 205 rfl rfl) _ _ (Tropic.spot_intro qq15 qq25 10 qq19 205 rfl rfl) qq169 qq173 (Tropic.Mag.twoMark qq15 qq20) :); have qq176 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq15 qq25 qq20 _
     (@Tropic.Mag.weak qq15 qq25 qq20 qq32 qq21 _ (Tropic.spot_intro qq15 qq25 1 qq21 205 rfl rfl) _ _ qq130 (Classical.byContradiction qq138) (Tropic.Step.cmp_z _ _ _ _ qq128) (Tropic.Mag.twoMark qq15 qq20)) 4) _
     (Tropic.Mag.plus _ _ _ _ qq174 _ qq175) :); have qq177 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq158 _ qq162) _ qq176 :); have qq178 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq15 qq25 0 qq16 205 rfl rfl) _ _
     (Tropic.spot_intro qq15 qq25 1 qq21 205 rfl rfl) qq128 qq18 _ (Tropic.Mag.plus _ _ _ _ qq157 _ qq177) (@Tropic.checked qq15 qq25 _ 205 rfl rfl) :); have qq179 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus qq15 qq25 qq20 _ qq158 _ qq161) _ (@Tropic.Mag.plus qq15 qq25 qq20 _ (@Tropic.Mag.times qq15 qq25 qq20 _ (@Tropic.Mag.strong qq15 qq25 qq20 qq2 qq16 _
     (Tropic.spot_intro qq15 qq25 0 qq16 205 rfl rfl) _ _ qq130 qq42 qq18) 4) _ (Tropic.Mag.plus _ _ _ _ qq174 _ qq175)) :); have qq180 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq15 qq25 qq20 _
     (@Tropic.Mag.plus qq15 qq25 qq20 _ qq27 _ qq30) _ (@Tropic.Mag.plus qq15 qq25 qq20 _ (Tropic.Mag.ofUnit _ _ qq20 _ qq151) _ (@Tropic.Mag.plus qq15 qq25 qq20 _ qq154 _ qq155))) _ qq179 :); have qq181 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro qq15 qq25 8 _ 205 rfl rfl) _ _ (Tropic.spot_intro qq15 qq25 2 qq4 205 rfl rfl) qq28 qq44 _ qq180 (@Tropic.checked qq15 qq25 _ 205 rfl rfl) :); have qq191 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ qq178 qq181) qq190 :); (Tropic.Mag.finish _ _ qq191 :) :); have qq193 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq15 qq25 10 qq19 205 rfl rfl) qq192 :);
     have qq196 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 10))) qq193 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 33))) (Tropic.Lin.ofGood _ _ _ qq9 _ _ _ qq194 qq195) :);
     have qq199 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 32))) (Tropic.Lin.ofGood _ _ _ qq9 _ _ _ qq197 qq198) _ qq196 :); have qq204 := (fun (qq200 : Tropic.Good qq15 true true qq9) =>
     have qq201 := (Tropic.Step.sign_zero qq15 qq9 (@And.left _ _ a) qq200 :); have qq202 := (Tropic.Step.prod_left qq15 qq9 qq22 qq10 (Tropic.Op.divRow qq15 qq9 qq4) qq201 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction qq149) qq51 qq202 :) :); have qq206 := (fun (qq165 : ¬Tropic.Cmp qq15 qq32 qq9 qq16) => have qq167 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq15 qq25 0 qq16 205 rfl rfl) qq165 :);
     have qq168 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq9 _ qq166) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 0))) qq167 :); (Tropic.Lin.finish qq15 qq25 true qq9 true (Tropic.Pack.spot (Nat.pow 205 4))
     (Tropic.spot_intro qq15 qq25 4 qq9 205 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 205 30)) (Tropic.Pack.spot (Nat.pow 205 0))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 205 31)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 205 32)) (Tropic.Pack.spot (Nat.pow 205 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 4))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 205 33)) (Tropic.Pack.spot (Nat.pow 205 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 30)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 0))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 32))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 33))))))
     (Tropic.Lin.plus _ _ _ _ _ qq168 _ qq199) 0 (@Tropic.checked qq15 qq25 _ 205 rfl rfl) qq204 :) :); have qq207 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq15 qq25 4 qq9 205 rfl rfl) _ _
     (Tropic.spot_intro qq15 qq25 0 qq16 205 rfl rfl) (Classical.byContradiction qq206) qq173 (Tropic.Mag.twoMark qq15 (Ej 0)) :); have qq209 := (fun (qq163 : Tropic.Cmp qq15 qq32 qq19 qq9) => have qq164 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq15 qq25 10 qq19 205 rfl rfl) _ _ (Tropic.spot_intro qq15 qq25 4 qq9 205 rfl rfl) qq163 (Tropic.Step.cmp_z _ _ _ _ qq160) (Tropic.Mag.twoMark qq15 (Ej 0)) :); have qq208 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq15 qq25 0 qq16 205 rfl rfl) _ _ (Tropic.spot_intro qq15 qq25 10 qq19 205 rfl rfl) qq160 qq18 _ (Tropic.Mag.plus _ _ _ _ qq164 _ qq207) (@Tropic.checked qq15 qq25 _ 205 rfl rfl) :);
     (Tropic.Mag.finish _ _ qq208 :) :); have qq210 := (Tropic.Mag.strong _ _ qq20 _ _ _ (Tropic.spot_intro qq15 qq25 4 qq9 205 rfl rfl) _ _ (Tropic.spot_intro qq15 qq25 10 qq19 205 rfl rfl) qq209 qq173 :);
     have qq211 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq15 qq25 qq20 _ (@Tropic.Mag.weak qq15 qq25 qq20 qq32 qq21 _ (Tropic.spot_intro qq15 qq25 1 qq21 205 rfl rfl) _ _ qq130 (Classical.byContradiction qq138)
     (Tropic.Step.cmp_z _ _ _ _ qq128) (Tropic.Mag.twoMark qq15 qq20)) 4) _ (Tropic.Mag.plus _ _ _ _ qq210 _ qq175) :); have qq212 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq158 _ qq162) _ qq211 :);
     have qq214 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq15 qq25 0 qq16 205 rfl rfl) _ _ (Tropic.spot_intro qq15 qq25 1 qq21 205 rfl rfl) qq128 qq18 _ (Tropic.Mag.plus _ _ _ _ qq157 _ qq212) qq213 :);
     have qq216 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq15 qq25 qq20 _ (@Tropic.Mag.plus qq15 qq25 qq20 _ qq27 _ qq30) _ (@Tropic.Mag.plus qq15 qq25 qq20 _ (Tropic.Mag.ofUnit _ _ qq20 _ qq151) _
     (@Tropic.Mag.plus qq15 qq25 qq20 _ qq154 _ qq155))) _ (Tropic.Mag.plus _ _ _ _ qq215 _ qq211) :); have qq217 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq15 qq25 8 _ 205 rfl rfl) _ _
     (Tropic.spot_intro qq15 qq25 2 qq4 205 rfl rfl) qq28 qq44 _ qq216 (@Tropic.checked qq15 qq25 _ 205 rfl rfl) :); have qq218 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq214 qq217) qq190 :);
     (Tropic.Mag.finish _ _ qq218 :)
   exact Classical.byContradiction qq219)

end Advert

end OAI.NumberTheory.EllipticRank.Casting
