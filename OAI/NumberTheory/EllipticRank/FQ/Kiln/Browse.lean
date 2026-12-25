-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Range
public import OAI.NumberTheory.EllipticRank.FQ.Countable

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

open Classical

namespace Stamp

/-- Internal validity check through depth `d`. -/
def Valid (d : ℝˢ) (s : Stamp a) := s.Fits ∧ s.depth ≤ d

def ensure (d : ℝˢ) (s : Stamp a) : Stamp a :=
  if s.Valid d then s else pad a

theorem Valid.ready {s : Stamp a} {d} (h : s.Valid d) (hd : d ≼ z.A) : s.Ready :=
  s.ready h.1 (by (set_option backward.isDefEq.respectTransparency false in
                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                   let q6 := Tropic.Step.one q5
                   let q7 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => z.A) (Tropic.fork q5 1 (fun h => depth s) fun h => d)) (Tropic.fork q5 3 (fun h => Tropic.Op.sub q5 q6 z.A) (Tropic.fork q5 4
                     (fun h => q6) fun h => Tropic.Op.sub q5 (depth s) d)) }
                   have q8 := Tropic.spot_intro q5 q7 3 (Tropic.Op.sub q5 q6 z.A) 7 rfl rfl
                   have q9 := @Iff.mp (1 ≤ z.A) (Tropic.Good q5 true true (Tropic.Op.sub q5 q6 z.A)) (Tropic.Op.leSub q5 q6 z.A) (And.left (Input.age_size z))
                   have q14 := fun (q3 : ¬Tropic.Promo q5 true q6 z.A) => have q10 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q7 0 z.A 7 rfl rfl) q3 :); have q11 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 7 0))) q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q8 q9) :); have q12 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q6 _
                     (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 0 _ 7 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 4 q6 7 rfl rfl) (@Tropic.Op.subRow q5 q6 _))) _ q11 :);
                     (Tropic.Lin.finish q5 q7 true q6 true (Tropic.Pack.spot (Nat.pow 7 4)) (@Tropic.spot_intro q5 _ 4 q6 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot
                        (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q12 0
                        (@Tropic.checked q5 q7 _ 7 rfl rfl) (Tropic.Step.pos_one q5) :)
                   have q15 := Tropic.Step.promo_cmp _ _ _ _ (byContradiction q14)
                   have q18 := fun (q16 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q16)
                   let q19 := Tropic.Step.two q5
                   have q22 := Tropic.spot_intro q5 q7 5 (Tropic.Op.sub q5 (depth s) d) 7 rfl rfl
                   have q23 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (depth s) d)) (Tropic.Op.leSub q5 (depth s) d) (And.right h)
                   have q35 := Tropic.checked q5 q7 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                   have q37 := fun (q1 : ¬Grow 2 (depth s) z.A) => have q28 := (fun (q26 : Tropic.Good q5 true true (depth s)) => have q27 := (Tropic.Step.sign_zero q5 (depth s) (@depth_nn z a s) q26 :); (Tropic.Step.cmp_z q5 q19
                     (depth s) z.A q1 q27 :) :); have q30 := (fun (q20 : ¬Tropic.Promo q5 true (depth s) d) => have q21 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q7 2 d 7 rfl rfl) q20 :);
                     have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5))) (Tropic.Lin.ofGood _ _ _ (depth s) _ _ _ q22 q23) :);
                     have q25 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q7 _ _ _ (@Tropic.Lin.radd q5 q7 _ _ (@Tropic.spot_intro q5 q7 5 _ 7 rfl rfl) d _ (Tropic.spot_intro q5 q7 2 d 7 rfl rfl) _ _ (Tropic.spot_intro q5 q7 1
                     (depth s) 7 rfl rfl) (@Tropic.Op.subRow q5 _ d))) _ q24 :); (Tropic.Lin.finish q5 q7 true (depth s) true (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.spot_intro q5 q7 1 (depth s) 7 rfl rfl) (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 5)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5))))) q25 0 (@Tropic.checked q5 q7 _ 7 rfl rfl) q28 :) :); have q31 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q30) :);
                     have q32 := (Tropic.Step.cmp_link _ q19 _ _ q31 (Tropic.Step.cmp_z q5 q19 (depth s) z.A q1) :); have q33 := (Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q5 q7 2 d 7 rfl rfl) _ _
                     (Tropic.spot_intro q5 q7 0 z.A 7 rfl rfl) hd q32 (Tropic.Mag.rootMark q5 q19) :); have q34 := (Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q5 q7 1 (depth s) 7 rfl rfl) _ _
                     (Tropic.spot_intro q5 q7 2 d 7 rfl rfl) q31 (Tropic.Step.cmp_z q5 q19 (depth s) z.A q1) (Tropic.Mag.rootMark q5 q19) :); have q36 := (Tropic.Mag.forceOut _ _ _ q19 _ _ (Tropic.spot_intro q5 q7 0 z.A 7 rfl rfl) _ _
                     (Tropic.spot_intro q5 q7 1 (depth s) 7 rfl rfl) q1 (Tropic.Step.cmp_link _ q19 _ _ q15 q18) _ (Tropic.Mag.plus _ _ _ _ q33 _ q34) q35 :); (Tropic.Mag.finish _ _ q36 :)
                   exact byContradiction q37))

theorem valid {s : Stamp a} (h : s.Ready) {d} (hd : s.depth ≤ d) : s.Valid d :=
  ⟨Batch.Ready.fits h,hd⟩

theorem valid_ensure {d} (hd : 0 ≤ d) (s : Stamp a) : (s.ensure d).Valid d := by
  unfold ensure
  split; assumption
  exact ⟨pad_fits,by simpa⟩

def encode (F : Frame) (a : Shape F.g) : Coin F a ↪ ℕ := by
  have := F.key_small
  have (t : F.C.Tok) : Finite (t.shape.Iso a) := Shape.finite_iso _ _
  have e := Countable.exists_injective_nat (Coin F a)
  exact ⟨e.choose,e.choose_spec⟩

def number (s : Stamp a) : ℕˢ := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Coin (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun ρ => ℕ) (fun ρ => DFunLike.coe (encode (delta% (delta% (delta% ρ.1).1).2)
  (delta% (delta% ρ.1).2)) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Coin (delta% (delta% ρ.1).2) (delta% ρ.2)) (stamps a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
  Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) s) (fixed ℕ) (by
                                     (set_option backward.isDefEq.respectTransparency false in
                                      have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q18 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2
                                        (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                        (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                        Coin ρ.1.2 ρ.2) _ _ q8 :); have q17 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Coin (q2 (q4.run (q10.run i))) (q5 (q10.run i))) (q12 : Rep q10.stage s q11) =>
                                        have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
                                        have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run i)) q13 (@Rep.reidx _ _ _ a.val q5 q6 q10) :); have q15 := (Transfer.Prog.models_push _
                                        (fun ρ => Coin ρ.1.2 ρ.2) (stamps a) _ s _ q11 q14 q12 :); have q16 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => DFunLike.coe (encode ρ.1.1.2 ρ.1.2) ρ.2) _ (fixed ℕ) _ q15
                                        (@Transfer.tr_std q10.stage Type ℕ) :); (Transfer.doneBase q10.stage _ q16 :) :); (Transfer.discharge _ _ (stamps a) _ _ q9 q17 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _
                                        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q18 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q20 :)
                                      exact Transfer.doneClose _ _ q22))

def ofNum (a : z.sig.Wire) (n : ℕˢ) : Stamp a :=
  @Transfer.Prog.read ((_ : { ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g // Shape.vol (delta% ρ.2) ≤ Nat.cast (delta% (delta% ρ.1).2).s.M }) × ℕ) (fun ρ => Coin (delta% (delta% (delta% (delta% ρ.1).1).1).2)
    (delta% (delta% (delta% ρ.1).1).2)) (fun (ρ : (_ : { ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g // Shape.vol (delta% ρ.2) ≤ Nat.cast (delta% (delta% ρ.1).2).s.M }) × ℕ) => @Function.invFun (Coin
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) ℕ (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       have q1 := @Subtype.property ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M) hpb0.fst
       let q2 := @Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun
         (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) => @LE.le Real Real.instLE (@Shape.vol ρ.1.2.g ρ.2) (@Nat.cast Real Real.instNatCast ρ.1.2.s.M)) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) (fun
         (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) PUnit.unit (@Sigma.snd PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) (@Sigma.fst (@Sigma PUnit.{1} fun
         (ρ : PUnit.{1}) => Frame) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (@Subtype.val (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) =>
         Shape ρ.2.g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) => @LE.le Real Real.instLE (@Shape.vol ρ.1.2.g ρ.2)
         (@Nat.cast Real Real.instNatCast ρ.1.2.s.M)) (@Sigma.fst (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) fun (ρ : @Sigma
         (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) => @LE.le Real Real.instLE (@Shape.vol ρ.1.2.g ρ.2) (@Nat.cast Real Real.instNatCast ρ.1.2.s.M)) (fun
         (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun
         (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) => @LE.le Real Real.instLE (@Shape.vol ρ.1.2.g ρ.2) (@Nat.cast Real Real.instNatCast ρ.1.2.s.M)) => Nat) hpb0))))) (@Sigma.snd (@Sigma PUnit.{1} fun
         (ρ : PUnit.{1}) => Frame) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) (@Subtype.val (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) =>
         Shape ρ.2.g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) => @LE.le Real Real.instLE (@Shape.vol ρ.1.2.g ρ.2)
         (@Nat.cast Real Real.instNatCast ρ.1.2.s.M)) (@Sigma.fst (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) fun (ρ : @Sigma
         (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) => @LE.le Real Real.instLE (@Shape.vol ρ.1.2.g ρ.2) (@Nat.cast Real Real.instNatCast ρ.1.2.s.M)) (fun
         (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun
         (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape ρ.2.g) => @LE.le Real Real.instLE (@Shape.vol ρ.1.2.g ρ.2) (@Nat.cast Real Real.instNatCast ρ.1.2.s.M)) => Nat) hpb0)))) q1
       have q3 := pad._proof_1 q2
       exact @Nonempty.intro (Coin hpb0.fst.val.fst.snd hpb0.fst.val.snd)
         (Coin.pad hpb0.fst.val.fst.snd hpb0.fst.val.snd q3)))) : ∀ (ρ : (_ : { ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g // Shape.vol (delta% ρ.2) ≤ Nat.cast (delta% (delta% ρ.1).2).s.M }) × ℕ), Nonempty (Coin (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2))) ρ) (DFunLike.coe (encode (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2))) (delta% ρ.2)) (Transfer.Prog.push { ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g // Shape.vol (delta% ρ.2) ≤ Nat.cast (delta% (delta% ρ.1).2).s.M } (fun (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g // Shape.vol (delta% ρ.2) ≤ Nat.cast (delta% (delta% ρ.1).2).s.M }) => ℕ) (fixed ℕ) (Transfer.Prog.assumeProof ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) => Shape.vol (delta% ρ.2) ≤ Nat.cast (delta% (delta% ρ.1).2).s.M) (Input.sz z a ≤ Input.M z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun (ρ : (_ : PUnit.{1}) × Frame) => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) (by
      (set_option backward.isDefEq.respectTransparency false in
       exact _root_.id (@pad._proof_2 z a)))) n) (stamps a) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q23 := _root_.id (@pad._proof_2 z a)
       have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q29 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
         (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z a.val) _ q8 :); have q10 := (Transfer.Prog.models_push _
         (fun ρ => ℝ) (fixed ℝ) _ (Input.sz z a) _ (fun i => Shape.vol (q5 i)) (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.M._proof_1 z) _ q7 :);
         have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.M z) _ (fun i => Nat.cast (q2 (q4.run i)).s.M) q10 q11 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q12 :); have q27 := (fun
         (q14 : Reidx q4.stage) (q15 : ∀ (i : ShelfModel.Sample), Shape.vol (q5 (q14.run i)) ≤ Nat.cast (q2 (q4.run (q14.run i))).s.M) => have q18 := (@Transfer.Prog.models_assumeProof q14.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g)
         (fun ρ => Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M) (Input.sz z a ≤ Input.M z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
         (fixed Frame) Transfer.Prog.empty z.f) a.val) (_root_.id (@pad._proof_2 z a)) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q14.run i))⟩, q5 (q14.run i)⟩) q15 (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ (@Transfer.Prog.models_push _
         (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q3 q4) q14)) (@Rep.reidx _ _ _ a.val q5 q6 q14)) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
         (fun i => q2 (q4.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q4) q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5
         (q14.run i)) q20 (@Rep.reidx _ _ _ a.val q5 q6 q14) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Coin ρ.1.2 ρ.2) _ _ q21 :); have q25 := (fun (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q14.stage n q16) =>
         have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q16 q18 q17 :); have q24 := (@Transfer.Prog.fits q14.stage ((_ : { ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g // Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M }) × ℕ)
         (fun ρ => Coin ρ.1.1.1.2 ρ.1.1.2) (fun (ρ : (_ : { ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g // Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M }) × ℕ) => @Function.invFun (Coin ρ.1.1.1.2 ρ.1.1.2) ℕ (Nonempty.intro
         (Coin.pad ρ.1.1.1.2 ρ.1.1.2 (pad._proof_1 ⟨⟨⟨PUnit.unit, ρ.1.1.1.2⟩, ρ.1.1.2⟩, ρ.1.2⟩))) (DFunLike.coe (encode ρ.1.1.1.2 ρ.1.1.2)) ρ.2)
         (Transfer.Prog.push { ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g // Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M } (fun (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g // Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M }) => ℕ) (fixed ℕ)
         (Transfer.Prog.assumeProof ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) => Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M) (Input.sz z a ≤ Input.M z) (Transfer.Prog.push
         ((_ : PUnit.{1}) × Frame) (fun (ρ : (_ : PUnit.{1}) × Frame) => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) q23) n) (stamps a) (fun i =>
         ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q14.run i))⟩, q5 (q14.run i)⟩, q15 i⟩, q16 i⟩) q19 q22 :); (Transfer.doneBase q14.stage _ q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage Type ℕ) q25 :) :);
         (Transfer.dischargeProof _ _ _ (_root_.id (@pad._proof_2 z a)) _ q13 q27 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
         (@Transfer.Prog.models_empty q1) q3)) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q31 :)
       exact Transfer.doneClose _ _ q33))

@[simp] theorem of_number (s : Stamp a) : ofNum a s.number = s := by
  (suffices q0 : ∀ (F : Frame), ∀ (l : Shape F.g), ∀ (capture : Shape.vol l ≤ Nat.cast F.s.M), ∀ (x7 : Coin F l), @Eq (Coin F l) (@Function.invFun (Coin F l) ℕ (ofNum._proof_1 ⟨⟨⟨⟨PUnit.unit, F⟩, l⟩, capture⟩, DFunLike.coe (encode F l) x7⟩)
     (DFunLike.coe (encode F l)) (DFunLike.coe (encode F l) x7)) x7 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q9 := Input.shapes z
      let q45 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val
      have q51 := _root_.id (@pad._proof_2 z a)
      have q61 := fun (q29 : ShelfModel.Stage) => have q59 := (fun (q30 : ShelfModel.Sample → Frame) (q31 : Rep q29 z.f q30) => have q57 := (fun (q32 : Reidx q29) (q33 : (i : ShelfModel.Sample) → Shape (q30 (q32.run i)).g)
        (q34 : Rep q32.stage a.val q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q30 (q32.run i)) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx q31 q32) :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ q33 q35 q34 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z a.val) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (Input.sz z a) _ (fun i => Shape.vol (q33 i)) (@Transfer.Prog.models_empty q32.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.M z) _ (fun i => Nat.cast (q30 (q32.run i)).s.M) q38
        (@Transfer.Prog.rep_read _ _ _ _ _ _ (Input.M._proof_1 z) _ q35) :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q39 :); have q55 := (fun (q41 : Reidx q32.stage) (q42 : ∀ (i : ShelfModel.Sample), Shape.vol
        (q33 (q41.run i)) ≤ Nat.cast (q30 (q32.run (q41.run i))).s.M) => have q46 := (@Transfer.Prog.models_assumeProof q41.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M)
        (Input.sz z a ≤ Input.M z) q45 (_root_.id (@pad._proof_2 z a)) (fun i => ⟨⟨PUnit.unit, q30 (q32.run (q41.run i))⟩, q33 (q41.run i)⟩) q42 (@Transfer.Prog.models_push _ _ _ q9 _ a.val _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q31 q32) q41)) (@Rep.reidx _ q9 _ a.val q33 q34 q41)) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
        (fun i => q30 (q32.run (q41.run i))) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx q31 q32) q41) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q33 (q41.run i)) q48
        (@Rep.reidx _ q9 _ a.val q33 q34 q41) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Coin ρ.1.2 ρ.2) _ _ q49 :); have q53 := (fun (q43 : ShelfModel.Sample → ℕ) (q44 : Rep q41.stage (number s) q43) =>
        have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (number s) _ q43 q46 q44 :); have q52 := (@Transfer.Prog.fits q41.stage
        ((_ : { ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g // Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M }) × ℕ) (fun ρ => Coin ρ.1.1.1.2 ρ.1.1.2) (fun
        (ρ : (_ : { ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g // Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M }) × ℕ) => @Function.invFun (Coin ρ.1.1.1.2 ρ.1.1.2) ℕ (Nonempty.intro (Coin.pad ρ.1.1.1.2 ρ.1.1.2 (pad._proof_1
        ⟨⟨⟨PUnit.unit, ρ.1.1.1.2⟩, ρ.1.1.2⟩, ρ.1.2⟩))) (DFunLike.coe (encode ρ.1.1.1.2 ρ.1.1.2)) ρ.2) (Transfer.Prog.push { ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g // Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M } (fun
        (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g // Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M }) => ℕ) (fixed ℕ) (Transfer.Prog.assumeProof ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun
        (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) => Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M) (Input.sz z a ≤ Input.M z) q45 q51) (number s)) (stamps a) (fun i => ⟨⟨⟨⟨PUnit.unit, q30 (q32.run (q41.run i))⟩, q33
        (q41.run i)⟩, q42 i⟩, q43 i⟩) q47 q50 :); (Transfer.doneBase q41.stage _ q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41.stage Type ℕ) q53 :) :); (Transfer.dischargeProof _ _ _ (_root_.id
        (@pad._proof_2 z a)) _ q40 q55 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType q29 _ _ _ _ (@Transfer.Prog.models_push q29 (PUnit.{1}) _ _ _ z.f _ q30 (@Transfer.Prog.models_empty q29) q31)) q57 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type 2) Frame) q59 :)
      have q86 := fun (q65 : ShelfModel.Stage) => have q84 := (fun (q66 : ShelfModel.Sample → Frame) (q67 : Rep q65 z.f q66) => have q82 := (fun (q68 : Reidx q65) (q69 : (i : ShelfModel.Sample) → Shape (q66 (q68.run i)).g)
        (q70 : Rep q68.stage a.val q69) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q66 (q68.run i)) (@Transfer.Prog.models_empty q68.stage) (Rep.reidx q67 q68) :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ q69 q71 q70 :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => Coin ρ.1.2 ρ.2) _ _ q72 :); have q81 := (fun (q74 : Reidx q68.stage)
        (q75 : (i : ShelfModel.Sample) → Coin (q66 (q68.run (q74.run i))) (q69 (q74.run i))) (q76 : Rep q74.stage s q75) => have q77 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q66 (q68.run (q74.run i)))
        (@Transfer.Prog.models_empty q74.stage) (Rep.reidx (Rep.reidx q67 q68) q74) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q69 (q74.run i)) q77 (@Rep.reidx _ q9 _ a.val q69 q70 q74) :);
        have q79 := (Transfer.Prog.models_push _ (fun ρ => Coin ρ.1.2 ρ.2) (stamps a) _ s _ q75 q78 q76 :); have q80 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => DFunLike.coe (encode ρ.1.1.2 ρ.1.2) ρ.2) _ (fixed ℕ) _ q79
        (@Transfer.tr_std q74.stage Type ℕ) :); (Transfer.doneBase q74.stage _ q80 :) :); (Transfer.discharge _ _ (stamps a) _ _ q73 q81 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType q65 _ _ _ _
        (@Transfer.Prog.models_push q65 (PUnit.{1}) _ _ _ z.f _ q66 (@Transfer.Prog.models_empty q65) q67)) q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65 (Type 2) Frame) q84 :)
      have q108 := fun (q1 : ShelfModel.Stage) => have q106 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q104 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q102 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q6.run i))).g) (q8 : Rep q6.stage a.val q7) => have q100 := (fun (q10 : Reidx q6.stage) (q11 : ∀ (i : ShelfModel.Sample), q7 (q10.run i) = q7
        (q10.run i)) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q10) :);
        have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q7 (q10.run i)) q12 (@Rep.reidx _ q9 _ a.val q7 q8 q10) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z a.val) _ q13 :);
        have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.sz z a) _ (fun i => Shape.vol (q7 (q10.run i))) (@Transfer.Prog.models_empty q10.stage) q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
        (Input.M._proof_1 z) _ q12 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.M z) _ (fun i => Nat.cast (q2 (q4.run (q6.run (q10.run i)))).s.M) q15 q16 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q17 :); have q98 := (fun (q19 : Reidx q10.stage) (q20 : ∀ (i : ShelfModel.Sample), Shape.vol (q7 (q10.run (q19.run i))) ≤ Nat.cast (q2 (q4.run (q6.run (q10.run (q19.run i))))).s.M) => have q21 := (Rep.reidx
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q10) q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q10.run (q19.run i)))))
        (@Transfer.Prog.models_empty q19.stage) q21 :); have q23 := (Rep.reidx (@Rep.reidx _ q9 _ a.val q7 q8 q10) q19 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q7 (q10.run
        (q19.run i))) q22 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Coin ρ.1.2 ρ.2) _ _ q24 :); have q97 := (fun (q26 : Reidx q19.stage) (q27 : (i : ShelfModel.Sample) → Coin (q2 (q4.run (q6.run (q10.run (q19.run
        (q26.run i)))))) (q7 (q10.run (q19.run (q26.run i))))) (q28 : Rep q26.stage s q27) => have q63 := (fun (q62 : ShelfModel.Sample) => q20 (q26.run q62) :); have q64 := (@Transfer.Prog.models_assumeProof q26.stage
        ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M) (Input.sz z a ≤ Input.M z) q45 q51 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q6.run (q10.run (q19.run (q26.run i)))))⟩, q7 (q10.run (q19.run
        (q26.run i)))⟩) q63 (@Transfer.Prog.models_push _ _ _ q9 _ a.val _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ q21 q26)) (@Rep.reidx _ q9 _ a.val _ q23 q26)) :);
        have q87 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q10.run (q19.run (q26.run i)))))) (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ _ _ z.f _ q21 q26) :);
        have q88 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q9 _ a.val _ (fun i => q7 (q10.run (q19.run (q26.run i)))) q87 (Rep.reidx q23 q26) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Coin ρ.1.2 ρ.2)
        (stamps a) _ s _ q27 q88 q28 :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q86) _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (number s) _ (fun i => DFunLike.coe (encode (q2
        (q4.run (q6.run (q10.run (q19.run (q26.run i)))))) (q7 (q10.run (q19.run (q26.run i))))) (q27 i)) q64 q90 :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q61) _ q91 :); have q93 := (Transfer.tr_eq _ _
        (ofNum a (number s)) _ _ _ q92 q28 :); have q95 := (fun (q94 : ShelfModel.Sample) => q0 _ _ (q20 (q26.run q94)) (q27 q94) :); (Transfer.doneBase q26.stage _ (Transfer.finish _ _ q93 q95) :) :); (Transfer.discharge _ _
        (stamps a) _ _ q25 q97 :) :); (Transfer.dischargeProof _ _ _ (_root_.id (_root_.id (@pad._proof_2 z a))) _ q18 q98 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ q9 _ _ _ q7 q7 q8 q8) q100 :) :);
        (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q102 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q106 :)
      exact Transfer.doneClose _ _ q108); clear s; intro F l capture s)
  have := Nonempty.intro s
  exact Function.leftInverse_invFun (encode F l).injective s

theorem bound {P : Obj} [tp : Testable P] {a : P → z.sig.Wire}
    {s : ∀ p, Stamp (a p)} (ha : Legal a) (hs : Legal s) (h : ∀ p, (s p).Ready) :
    ∃ N : ℕ, ∀ p, (s p).depth ≤ z.A * (N:ℝˢ) := by
  rcases isEmpty_or_nonempty P with e|e
  · exact ⟨0,isEmptyElim⟩
  let f := opack fun p => (s p).depth
  have k (p) : f p = (s p).depth := opack_apply (by exact fun I => plot_fun fun J r x a_1 => Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => ℝ) (fun ρ =>
                                                      dmax ρ.1.1.2 ρ.2.l) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J) (plot_val (Plot.app (ha J) a_1))) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Coin ρ.1.2 ρ.2) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (fun ρ => Coin.batch ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
    Coin ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J) (plot_val (Plot.app (ha J) a_1))) (Plot.app
    (hs J) a_1))))) p
  obtain ⟨p,u⟩ : ∃ p, ∀ q, f q ≤ f p := by
    generalize f = g
    (suffices q0 : ∀ {P : Type u_1}, Finite P → Nonempty P → ∀ (g : P → ℝ), ∃ p, ∀ (q : P), g q ≤ g p from (by
        set_option backward.isDefEq.respectTransparency false in
        have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 P q2) => have q4 := (Transfer.tr_fact (IsHFinite P) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ P _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q45 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q43 := (fun (q7 : Reidx q5.stage)
          (q8 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q5.run (q7.run i)))) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ P _ (fun i => q2 (q5.run (q7.run i)))
          (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q9 (@Transfer.tr_std q7.stage Type ℝ) :);
          have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q41 := (fun (q12 : Reidx q7.stage) (q13 : (i : ShelfModel.Sample) → q2 (q5.run (q7.run (q12.run i))) → ℝ) (q14 : Rep q12.stage g q13) =>
          have q35 := (fun (q15 : Obj.El P) (q16 : Reidx q12.stage) (q17 : (i : ShelfModel.Sample) → q2 (q5.run (q7.run (q12.run (q16.run i))))) (q18 : Rep q16.stage q15 q17) => have q19 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q5) q7) q12) q16 :); have q33 := (fun (q20 : Obj.El P) (q21 : Reidx q16.stage) (q22 : (i : ShelfModel.Sample) → q2 (q5.run (q7.run (q12.run (q16.run (q21.run i)))))) (q23 : Rep q21.stage q20 q22) =>
          have q24 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ P _ (fun i => q2 (q5.run (q7.run (q12.run (q16.run (q21.run i)))))) (@Transfer.Prog.models_empty q21.stage)
          (@Rep.reidx _ _ _ P _ q19 q21) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q24 (@Transfer.tr_std q21.stage Type ℝ) :); have q26 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr P (fixed ℝ)) _ g _ (fun i => q13 (q16.run (q21.run i))) q25 (Rep.reidx (@Rep.reidx _ _ _ g q13 q14 q16) q21) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) P _ q20 _ q22 q26 q23 :);
          have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P (fixed ℝ) g q20) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval g q20) _ (fun i => q13 (q16.run (q21.run i)) (q22 i))
          (@Transfer.Prog.models_empty q21.stage) q28 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P (fixed ℝ) g q15) _ (@Transfer.Prog.models_push _ _ _ P _ q15 _ _ q26 (@Rep.reidx _ P _ q15 q17 q18 q21)) :);
          have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval g q15) _ (fun i => q13 (q16.run (q21.run i)) (q17 (q21.run i))) q29 q30 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q31 :) :);
          (@Transfer.tr_all q16.stage P (fun i => q2 (q5.run (q7.run (q12.run (q16.run i))))) (fun q => ieval g q ≤ ieval g q15) (fun i q => q13 (q16.run i) q ≤ q13 (q16.run i) (q17 i)) q19 q33 :) :); have q36 := (Transfer.tr_ex _ _
          (fun p => ∀ (q : Obj.El P), ieval g q ≤ ieval g p) (fun i p => ∀ (q : q2 (q5.run (q7.run (q12.run i)))), q13 i q ≤ q13 i p) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q12) q35 :); have q39 := (fun (q37 : ShelfModel.Sample) => q0
          (q6 (q7.run (q12.run q37))) (q8 (q12.run q37)) (q13 q37) :); (Transfer.doneBase q12.stage _ (Transfer.finish _ _ q36 q39) :) :); (Transfer.discharge _ _ (NSA.Arr P (fixed ℝ)) _ _ q11 q41 :) :); (Transfer.dischargeProof _ _ _ e _
          (Transfer.tr_nonempty _ _ (Rep.reidx q3 q5)) q43 :) :); (Transfer.dischargeProof _ _ _ (@Testable.finite _ tp) _ q4 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q47 :)
        exact Transfer.doneClose _ _ q49); clear P tp a s ha hs h e f k g; intro P v e g)
    exact Finite.exists_max _
  obtain ⟨n,t⟩ : (s p).depth ≼ z.A := Batch.Ready.depth (h p)
  refine ⟨2^n,fun q => ?_⟩
  rw [← k]
  refine (u q).trans ?_
  rw [k]
  simpa [abs_of_nonneg (show 0 ≤ z.A by (set_option backward.isDefEq.respectTransparency false in
                                         have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let qq3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }
                                         have qq4 := Tropic.spot_intro qq3 ({ base := 7, env := Tropic.fork qq3 0 (fun h => Tropic.Op.sub qq3 (Tropic.Step.one qq3) z.A) (Tropic.fork qq3 1 (fun h => z.A) fun h => Tropic.Step.one qq3) }) 0
                                           (Tropic.Op.sub qq3 (Tropic.Step.one qq3) z.A) 7 rfl rfl
                                         have qq5 := @Iff.mp (1 ≤ z.A) (Tropic.Good qq3 true true (Tropic.Op.sub qq3 (Tropic.Step.one qq3) z.A)) (Tropic.Op.leSub qq3 (Tropic.Step.one qq3) z.A) (And.left (Input.age_size z))
                                         have qq6 := Tropic.Lin.ofGood _ _ _ (Tropic.Step.one qq3) _ _ _ qq4 qq5
                                         have qq7 := Tropic.spot_intro qq3 ({ base := 7, env := Tropic.fork qq3 0 (fun h => Tropic.Op.sub qq3 (Tropic.Step.one qq3) z.A) (Tropic.fork qq3 1 (fun h => z.A) fun h =>
                                           Tropic.Step.one qq3) }) 1 z.A 7 rfl rfl
                                         have qq12 := fun (qq1 : ¬0 ≤ z.A) => have qq8 := (Tropic.Lin.ofGood _ _ true (Tropic.Step.one qq3) true _ _ qq7 (Tropic.Step.sign_cover qq3 z.A qq1) :); have qq9 := (Tropic.Lin.plus _ _ _ _
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) qq8 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) qq6 :); have qq10 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero _ _ _ _ _
                                           (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ qq9 :);
                                           (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ qq10 0 (@Tropic.checked qq3 _ _ 7 rfl rfl) (Tropic.Step.pos_one qq3) :)
                                         exact byContradiction qq12)),mul_comm] using (le_abs_self _).trans t

end Stamp

theorem std_nat (n : ℕ) : 0 ≤ (n:ℝˢ) ∧ (n:ℝˢ) ≼ 1 := by
  induction n with
  | zero => rw [Nat.cast_zero]; (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                 have q5 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
                                 have q7 := fun (q6 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) (Tropic.Step.zero q4) (Tropic.Step.one q4)) => Tropic.Step.cmp_z _ _ _ _ q6 rfl
                                 have q8 := @And.intro (@LE.le (Obj.El (fixed ℝ)) _ 0 0) (@Grow (Obj.El (fixed ℝ)) _ _ 2 0 1) (Tropic.Step.of_zero _ _ true q5) (byContradiction q7)
                                 have q9 := fun (q1 : @Not (@And (@LE.le (Obj.El (fixed ℝ)) _ 0 0) (@Grow (Obj.El (fixed ℝ)) _ _ 2 0 1))) => q1 q8
                                 exact byContradiction q9)
  | succ n ih => rw [Nat.cast_succ]; (set_option backward.isDefEq.respectTransparency false in
                                      let q2 : (Obj.El (fixed ℝ)) := Nat.cast n + 1
                                      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                      let q7 := Tropic.Step.two q6
                                      let q8 := Tropic.Step.one q6
                                      have q11 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q2) fun h => Nat.cast n) }) 2 (Nat.cast n) 7 rfl rfl
                                      have q12 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q2) fun h => Nat.cast n) }) 0 q8 7 rfl rfl
                                      have q13 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q2) fun h => Nat.cast n) }) 1 q2 7 rfl rfl
                                      have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (@Eq.refl (Obj.El (fixed ℝ)) q2)
                                      have q15 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                      have q16 := Tropic.Lin.ofGood _ _ true q8 false _ _ q11 (And.left ih)
                                      have q19 := fun (q10 : ¬Tropic.Promo q6 true q8 q2) => have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 2)) q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))
                                        (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q13 q10) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q6 _ 0 q8 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q15 _ q17) 0 (@Tropic.checked q6 _ _ 7 rfl rfl)
                                                                                           (Tropic.Step.pos_one q6) :)
                                      have q21 := fun (q9 : ¬Tropic.Good q6 true false q2) => Tropic.Step.promo_sign _ _ _ _ (byContradiction q19) (Tropic.Step.sign_cover _ _ q9)
                                      have q26 := fun (q24 : Tropic.Good q6 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q24)
                                      have q28 := Tropic.Step.promo_sign _ _ _ _ (byContradiction q19)
                                      have q31 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q2) fun h => Nat.cast n) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) 1))) 7 rfl rfl
                                      have q34 := Tropic.Step.promo_cmp _ _ _ _ (byContradiction q19)
                                      have q38 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q2) fun h => Nat.cast n) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                      have q40 := fun (q1 : ¬(0 ≤ q2 ∧ Grow 2 q2 1)) => have q23 := (fun (q4 : Tropic.Cmp q6 q7 q2 q8) => have q22 := (@And.intro (0 ≤ q2) (Grow 2 q2 1) (byContradiction q21) q4 :); (q1 q22 :) :);
                                        have q33 := (fun (q27 : ¬Tropic.Cmp q6 q7 q2 (Nat.cast n)) => have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q23)
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q11 q27) :); have q30 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q14) _ q29 :);
                                        (Tropic.Lin.finish q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q2) fun h => Nat.cast n) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) q13 (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q30 0 q31 q28 :) :); have q35 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q33)
                                        (Tropic.Step.cmp_link _ q7 _ _ q34 q26) :); have q36 := (Tropic.Mag.weak _ _ _ q7 _ _ q11 _ _ q12 (And.right ih) q35 (Tropic.Mag.rootMark q6 q7) :); have q37 := (Tropic.Mag.plus _ _ _ _ q36 _
                                        (@Tropic.Mag.weak q6 _ q7 q7 q2 _ q13 _ _ q11 (byContradiction q33) (Tropic.Step.cmp_link _ q7 _ _ q34 q26) (Tropic.Mag.rootMark q6 q7)) :);
                                        have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q13 q23 q26 _ q37 q38 :); (Tropic.Mag.finish _ _ q39 :)
                                      exact byContradiction q40)

/-- Zone from code: stamp, ensure valid through `A*n`. -/
def browse (z : Input) (n : ℕ) (a : z.sig.Wire) (i : ℕˢ) : (C z).Zone a :=
  let d := z.A * n
  ((Stamp.ofNum a i).ensure d).batch.zone
    ((Stamp.valid_ensure (show 0 ≤ d by unfold d; (set_option backward.isDefEq.respectTransparency false in
                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                   let q7 := Tropic.Step.one q4
                                                   have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q7 z.A) (Tropic.fork q4 1 (fun h => z.A) fun h => q7) }) 1 z.A 7 rfl rfl
                                                   have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q7 z.A) (Tropic.fork q4 1 (fun h => z.A) fun h => q7) }) 0
                                                     (Tropic.Op.sub q4 q7 z.A) 7 rfl rfl
                                                   have q11 := @Iff.mp (1 ≤ z.A) (Tropic.Good q4 true true (Tropic.Op.sub q4 q7 z.A)) (Tropic.Op.leSub q4 q7 z.A) (And.left (Input.age_size z))
                                                   have q15 := fun (q1 : ¬0 ≤ z.A * Nat.cast n) => have q6 := (fun (q2 : Tropic.Good q4 true false z.A) => have q5 := (Tropic.Step.prod_sign q4 z.A (Nat.cast n)
                                                     (z.A * Nat.cast n) rfl false false q2 (And.left (std_nat n)) :); (q1 q5 :) :); have q9 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q8 (Tropic.Step.sign_cover _ _ q6) :);
                                                     have q12 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                                     (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q10 q11) :); have q13 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero _ _ _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _
                                                     (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q12 :);
                                                     (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ q13 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                   exact byContradiction q15)) _).ready (by unfold d; (set_option backward.isDefEq.respectTransparency false in
                                                                                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                       let q3 := z.A * Nat.cast n
                                                                                                       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                       let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                                       let q8 := Tropic.Step.two q6
                                                                                                       have q10 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => z.A) fun h => q3) (Tropic.fork q6 2
                                                                                                         (fun h => Tropic.Step.one q6) fun h => Nat.cast n) }) 2 (Tropic.Step.one q6) 9 rfl rfl
                                                                                                       have q11 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q10)
                                                                                                       have q18 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => z.A) fun h => q3) (Tropic.fork q6 2
                                                                                                         (fun h => Tropic.Step.one q6) fun h => Nat.cast n) }) 0 z.A 9 rfl rfl
                                                                                                       have q19 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => z.A) fun h => q3) (Tropic.fork q6 2
                                                                                                         (fun h => Tropic.Step.one q6) fun h => Nat.cast n) }) 1 q3 9 rfl rfl
                                                                                                       have q20 := Tropic.checked q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => z.A) fun h => q3) (Tropic.fork q6 2
                                                                                                         (fun h => Tropic.Step.one q6) fun h => Nat.cast n) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1))
                                                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3)))
                                                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap
                                                                                                         (Tropic.Pack.spot (Nat.pow 9 3))))))) 9 rfl rfl
                                                                                                       have q22 := fun (q1 : ¬Grow 2 q3 z.A) => have q9 := (fun (q4 : Tropic.Good q6 false false z.A) =>
                                                                                                         have q7 := (Tropic.Step.prod_left q6 z.A (Nat.cast n) q3 rfl q4 :); (Tropic.Step.cmp_z q6 q8 q3 z.A q1 q7 :) :); have q14 := (fun
                                                                                                         (q12 : Tropic.Good q6 false false (Nat.cast n)) => have q13 := (Tropic.Step.prod_right q6 z.A (Nat.cast n) q3 rfl q12 :);
                                                                                                         (Tropic.Step.cmp_z q6 q8 q3 z.A q1 q13 :) :); have q15 := (Tropic.Mag.weak _ _ _ q8 _ _ (@Tropic.spot_intro q6 _ 3 _ 9 rfl rfl) _ _ q10
                                                                                                         (And.right (std_nat n)) q14 (Tropic.Mag.rootMark q6 q8) :); have q16 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q8 _
                                                                                                         (@Tropic.Mag.ofMul q6 _ _ _ (@Tropic.spot_intro q6 _ 0 _ 9 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 3 _ 9 rfl rfl) q3 _
                                                                                                         (@Tropic.spot_intro q6 _ 1 q3 9 rfl rfl) rfl (@Tropic.Step.cmp_z q6 q8 q3 _ q1))) _ q15 :); have q17 := (Tropic.Mag.plus _ _ _ _
                                                                                                         (Tropic.Mag.ofUnit _ _ q8 _ q11) _ q16 :); have q21 := (Tropic.Mag.forceOut _ _ _ q8 _ _ q18 _ _ q19 q1 q9 _ q17 q20 :);
                                                                                                         (Tropic.Mag.finish _ _ q21 :)
                                                                                                       exact byContradiction q22)))

set_option maxRecDepth 100000 in
theorem legal_browse (z : Input) (n) : Legal (browse z n) := by unfold browse; (set_option backward.isDefEq.respectTransparency false in
                                                                                let q5 := (Input.sig z).toKnobs
                                                                                let q14 := z.A * Nat.cast n
                                                                                have q17 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Frame)))
                                                                                let q18 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f
                                                                                let q19 := fun (ρ : (_ : PUnit.{1}) × Frame) => Shape ρ.2.g
                                                                                let q44 := fun (ρ : Sigma q19) => Shape.vol ρ.2 ≤ Nat.cast ρ.1.2.s.M
                                                                                have q54 := @Subtype.property (Sigma q19) q44
                                                                                have q64 := fun (q60 : (_ : Subtype q44) × ℕ) => have q61 := (@Subtype.property (Sigma q19) q44 q60.fst :); have q62 := (Stamp.pad._proof_1
                                                                                  (⟨⟨⟨PUnit.unit, q60.fst.val.fst.snd⟩, q60.fst.val.snd⟩, q61⟩) :);
                                                                                  (@Nonempty.intro (Coin q60.fst.val.fst.snd q60.fst.val.snd) (Coin.pad q60.fst.val.fst.snd q60.fst.val.snd q62) :)
                                                                                let q75 := fun (ρ : Sigma q19) => Bundle (Catalog.tokens ρ.1.2.C) ρ.2
                                                                                have q93 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                let q94 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q93 }
                                                                                let q97 := Tropic.Step.one q94
                                                                                have q98 := Tropic.spot_intro q94 ({ base := 7, env := Tropic.fork q94 0 (fun h => Tropic.Op.sub q94 q97 z.A) (Tropic.fork q94 1 (fun h => z.A) fun h =>
                                                                                  q97) }) 1 z.A 7 rfl rfl
                                                                                have q100 := Tropic.spot_intro q94 ({ base := 7, env := Tropic.fork q94 0 (fun h => Tropic.Op.sub q94 q97 z.A) (Tropic.fork q94 1 (fun h => z.A) fun h =>
                                                                                  q97) }) 0 (Tropic.Op.sub q94 q97 z.A) 7 rfl rfl
                                                                                have q101 := @Iff.mp (1 ≤ z.A) (Tropic.Good q94 true true (Tropic.Op.sub q94 q97 z.A)) (Tropic.Op.leSub q94 q97 z.A) (And.left (Input.age_size z))
                                                                                have q105 := fun (q91 : ¬0 ≤ q14) => have q96 := (fun (q92 : Tropic.Good q94 true false z.A) => have q95 := (Tropic.Step.prod_sign q94 z.A
                                                                                  (Nat.cast n) q14 rfl false false q92 (And.left (std_nat n)) :); (q91 q95 :) :); have q99 := (Tropic.Lin.ofGood _ _ true q97 true _ _ q98
                                                                                  (Tropic.Step.sign_cover _ _ q96) :); have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q99 (Tropic.Pack.swap
                                                                                  (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofGood _ _ _ q97 _ _ _ q100 q101) :); have q103 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero _ _ _ _ _
                                                                                  (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl)
                                                                                  (@Tropic.Op.subRow _ _ _))) _ q102 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ q103 0 (@Tropic.checked q94 _ _ 7 rfl rfl)
                                                                                                                            (Tropic.Step.pos_one q94) :)
                                                                                have q108 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                let q111 := Tropic.Step.two q94
                                                                                have q113 := Tropic.spot_intro q94 ({ base := 9, env := Tropic.fork q94 1 (Tropic.fork q94 0 (fun h => z.A) fun h => q14) (Tropic.fork q94 2 (fun h => q97)
                                                                                  fun h => Nat.cast n) }) 2 q97 9 rfl rfl
                                                                                have q114 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q113)
                                                                                have q121 := Tropic.spot_intro q94 ({ base := 9, env := Tropic.fork q94 1 (Tropic.fork q94 0 (fun h => z.A) fun h => q14) (Tropic.fork q94 2 (fun h => q97)
                                                                                  fun h => Nat.cast n) }) 0 z.A 9 rfl rfl
                                                                                have q122 := Tropic.spot_intro q94 ({ base := 9, env := Tropic.fork q94 1 (Tropic.fork q94 0 (fun h => z.A) fun h => q14) (Tropic.fork q94 2 (fun h => q97)
                                                                                  fun h => Nat.cast n) }) 1 q14 9 rfl rfl
                                                                                have q123 := Tropic.checked q94 ({ base := 9, env := Tropic.fork q94 1 (Tropic.fork q94 0 (fun h => z.A) fun h => q14) (Tropic.fork q94 2 (fun h => q97)
                                                                                  fun h => Nat.cast n) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                                                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                                                                                  (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap
                                                                                  (Tropic.Pack.spot (Nat.pow 9 3))))))) 9 rfl rfl
                                                                                have q125 := fun (q107 : ¬Grow 2 q14 z.A) => have q112 := (fun (q109 : Tropic.Good q94 false false z.A) => have q110 := (Tropic.Step.prod_left q94 z.A
                                                                                  (Nat.cast n) q14 rfl q109 :); (Tropic.Step.cmp_z q94 q111 q14 z.A q107 q110 :) :); have q117 := (fun (q115 : Tropic.Good q94 false false (Nat.cast n)) =>
                                                                                  have q116 := (Tropic.Step.prod_right q94 z.A (Nat.cast n) q14 rfl q115 :); (Tropic.Step.cmp_z q94 q111 q14 z.A q107 q116 :) :);
                                                                                  have q118 := (Tropic.Mag.weak _ _ _ q111 _ _ (@Tropic.spot_intro q94 _ 3 _ 9 rfl rfl) _ _ q113 (And.right (std_nat n)) q117 (Tropic.Mag.rootMark q94 q111) :);
                                                                                  have q119 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q94 _ q111 _ (@Tropic.Mag.ofMul q94 _ _ _ (@Tropic.spot_intro q94 _ 0 _ 9 rfl rfl) _ _
                                                                                  (@Tropic.spot_intro q94 _ 3 _ 9 rfl rfl) q14 _ (@Tropic.spot_intro q94 _ 1 q14 9 rfl rfl) rfl (@Tropic.Step.cmp_z q94 q111 q14 _ q107))) _ q118 :);
                                                                                  have q120 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q111 _ q114) _ q119 :);
                                                                                  have q124 := (Tropic.Mag.forceOut _ _ _ q111 _ _ q121 _ _ q122 q107 q112 _ q120 q123 :); (Tropic.Mag.finish _ _ q124 :)
                                                                                let q130 := Lab.model (Slice Oracle.master (cold z))
                                                                                have q135 := fun (q131 : q5.Wire) (q132 : Obj.El (fixed ℕ)) => have q133 := (@Stamp.valid_ensure z q131 _ (_root_.id (byContradiction q105))
                                                                                  (Stamp.ofNum q131 q132) :); (Stamp.Valid.ready q133 (_root_.id (byContradiction q125)) :)
                                                                                exact fun (q1 : Probe) => have q137 := (fun (q2 : Probe) (q3 : Obj.El (NSA.Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → q5.Wire) (q6 : Plot q4) =>
                                                                                  have q129 := (fun (q7 : Probe) (q8 : Obj.El (NSA.Arr q7.obj q2.obj)) (q9 : Obj.El q7.obj → Obj.El (fixed ℕ)) (q10 : Plot q9) => have q11 := (Plot.app
                                                                                  (@legal_ieval_const q7.obj q2.obj q8 q7) (plot_id q7) :); have q12 := (Plot.app (@Batch.legal_zone z q7) (Plot.app (Plot.asLegal q6 q7) q11) :);
                                                                                  have q16 := (fun (q13 : Obj.El q7.obj) => @Stamp.batch._proof_1 z (q4 (ieval q8 q13)) (Stamp.ensure q14 (Stamp.ofNum (q4 (ieval q8 q13)) (q9 q13))) :);
                                                                                  have q20 := (Transfer.Prog.plot_push _ q19 (@legal_auto _ _ _ q17 q18 q7) (plot_val (Plot.app (Plot.asLegal q6 q7) q11)) :); have q23 := (fun
                                                                                  (q21 : Obj.El q7.obj) => @Stamp.batch._proof_1 z (q4 (ieval q8 q21)) (Stamp.ofNum (q4 (ieval q8 q21)) (q9 q21)) :); have q67 := (fun (q65 : Obj.El q7.obj) =>
                                                                                  _root_.id (@Stamp.pad._proof_2 z (q4 (ieval q8 q65))) :); have q68 : (∀ (q24 : Obj.El q7.obj), @Transfer.Prog.Fits ((_ : Subtype q44) × ℕ) (fun ρ =>
                                                                                                                                              Coin ρ.fst.val.fst.snd ρ.fst.val.snd) (fun (ρ : (_ : Subtype q44) × ℕ) => @Function.invFun
                                                                                                                                              (Coin ρ.fst.val.fst.snd ρ.fst.val.snd) ℕ (q64 ρ) (DFunLike.coe
                                                                                                                                              (Stamp.encode ρ.fst.val.fst.snd ρ.fst.val.snd)) ρ.snd) (Transfer.Prog.push (Subtype q44) (fun ρ =>
                                                                                                                                              ℕ) (fixed ℕ) (Transfer.Prog.assumeProof (Sigma q19) q44 (Input.sz z (q4
                                                                                                                                              (ieval q8 q24)) ≤ Input.M z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) q19
                                                                                                                                              (Input.shapes z) q18 (q4 (ieval q8 q24)).val) (q67 q24)) (q9 q24)) (stamps (q4
                                                                                                                                              (ieval q8 q24)))) := (fun (q24 : Obj.El q7.obj) => let q32 : (Input.Reg z) := q4 (ieval q8 q24);
                                                                                  have q48 := (_root_.id (@Stamp.pad._proof_2 z q32) :); have q59 := (fun (q25 : ShelfModel.Stage) => have q57 := (fun (q26 : ShelfModel.Sample → Frame)
                                                                                  (q27 : Rep q25 z.f q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q26 (@Transfer.Prog.models_empty q25) q27 :);
                                                                                  have q55 : (∀ (q29 : Reidx q25), ∀ (q30 : (i : ShelfModel.Sample) → Shape (q26 (q29.run i)).g), (Rep q29.stage q32.val q30) → @Transfer.Need q29.stage
                                                                                    (Transfer.charge ShelfModel.Stage.first (std ℕ) (q9 q24)) (@Transfer.Prog.Fits ((_ : Subtype q44) × ℕ) (fun ρ => Coin ρ.fst.val.fst.snd ρ.fst.val.snd) (fun
                                                                                    (ρ : (_ : Subtype q44) × ℕ) => @Function.invFun (Coin ρ.fst.val.fst.snd ρ.fst.val.snd) ℕ (Nonempty.intro (Coin.pad ρ.fst.val.fst.snd ρ.fst.val.snd
                                                                                    (Stamp.pad._proof_1 ⟨⟨⟨PUnit.unit, ρ.fst.val.fst.snd⟩, ρ.fst.val.snd⟩, q54 ρ.fst⟩))) (DFunLike.coe (Stamp.encode ρ.fst.val.fst.snd ρ.fst.val.snd)) ρ.snd)
                                                                                    (Transfer.Prog.push (Subtype q44) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.assumeProof (Sigma q19) q44 (Input.sz z q32 ≤ Input.M z) (Transfer.Prog.push
                                                                                    ((_ : PUnit.{1}) × Frame) q19 (Input.shapes z) q18 q32.val) q48) (q9 q24)) (stamps q32))) := (fun (q29 : Reidx q25) (q30 : (i : ShelfModel.Sample) → Shape
                                                                                  (q26 (q29.run i)).g) (q31 : Rep q29.stage q32.val q30) => have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z q32.val) _
                                                                                  (@Transfer.Prog.models_push _ _ q19 _ q18 _ _ q30 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q29.stage)
                                                                                  (@Rep.reidx q25 _ _ z.f q26 q27 q29)) q31) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.sz z q32) _ (fun i => Shape.vol
                                                                                  (q30 i)) (@Transfer.Prog.models_empty q29.stage) q33 :); let q35 := (fun i => q26 (q29.run i) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                                                  (fixed Frame) _ z.f _ q35 (@Transfer.Prog.models_empty q29.stage) (Rep.reidx q27 q29) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                  (Input.M._proof_1 z) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.M z) _ (fun i => Nat.cast ((fun i => q26
                                                                                  (q29.run i)) i).s.M) q34 q37 :); have q39 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q38 :); have q52 := (fun (q40 : Reidx q29.stage)
                                                                                  (q41 : ∀ (i : ShelfModel.Sample), Shape.vol (q30 (q40.run i)) ≤ Nat.cast ((fun i => q26 (q29.run i)) (q40.run i)).s.M) =>
                                                                                  have q45 := (@Transfer.Prog.models_assumeProof q40.stage (Sigma q19) q44 (Input.sz z q32 ≤ Input.M z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) q19
                                                                                  (Input.shapes z) q18 q32.val) (_root_.id (@Stamp.pad._proof_2 z q32)) (fun i => ⟨⟨PUnit.unit, (fun i => (fun i => q26 (q29.run i)) (q40.run i)) i⟩, (fun i =>
                                                                                  q30 (q40.run i)) i⟩) q41 (@Transfer.Prog.models_push _ _ q19 _ q18 _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
                                                                                  (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f q35 (Rep.reidx q27 q29) q40)) (@Rep.reidx _ _ _ _ q30 q31 q40)) :);
                                                                                  have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Coin ρ.1.2 ρ.2) _ _ (@Transfer.Prog.models_push _ _ q19 _ q18 _ _ _ (@Transfer.Prog.models_push _
                                                                                  (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f q35 (Rep.reidx q27 q29) q40)) (@Rep.reidx _ _ _ _ q30 q31 q40)) :);
                                                                                  have q50 := (fun (q42 : ShelfModel.Sample → ℕ) (q43 : Rep q40.stage (q9 q24) q42) => have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                                                  (q9 q24) _ q42 q45 q43 :); have q49 := (@Transfer.Prog.fits q40.stage ((_ : Subtype q44) × ℕ) (fun ρ => Coin ρ.1.1.1.2 ρ.1.1.2) (fun
                                                                                  (ρ : (_ : Subtype q44) × ℕ) => @Function.invFun (Coin ρ.1.1.1.2 ρ.1.1.2) ℕ (Nonempty.intro (Coin.pad ρ.1.1.1.2 ρ.1.1.2 (Stamp.pad._proof_1
                                                                                  ⟨⟨⟨PUnit.unit, ρ.1.1.1.2⟩, ρ.1.1.2⟩, ρ.1.2⟩))) (DFunLike.coe (Stamp.encode ρ.1.1.1.2 ρ.1.1.2)) ρ.2) (Transfer.Prog.push (Subtype q44) (fun ρ => ℕ) (fixed ℕ)
                                                                                  (Transfer.Prog.assumeProof (Sigma q19) q44 (Input.sz z q32 ≤ Input.M z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) q19 (Input.shapes z) q18 q32.val) q48)
                                                                                  (q9 q24)) (stamps q32) (fun i => ⟨⟨⟨⟨PUnit.unit, (fun i => (fun i => q26 (q29.run i)) (q40.run i)) i⟩, (fun i => q30
                                                                                  (q40.run i)) i⟩, q41 i⟩, q42 i⟩) q46 q47 :); (Transfer.doneBase q40.stage _ q49 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                  (@Transfer.tr_std q40.stage Type ℕ) q50 :) :); (Transfer.dischargeProof _ _ _ (_root_.id (@Stamp.pad._proof_2 z q32)) _ q39 q52 :) :); (Transfer.discharge _ _
                                                                                  (Input.shapes z) _ _ (Transfer.Prog.rep_readType _ q19 _ _ q28) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 (Type 2) Frame) q57 :) :);
                                                                                  (Transfer.doneClose _ _ q59 :) :); have q71 := (fun (q69 : Obj.El q7.obj) => _root_.id (@Stamp.pad._proof_2 z (q4 (ieval q8 q69))) :);
                                                                                  have q72 := (@Transfer.Prog.plot_assumeProof _ _ q44 _ _ q71 q20 :); have q73 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q68 (Transfer.Prog.plot_push _
                                                                                  (fun ρ => ℕ) q72 q10) :); have q74 := (@Transfer.Prog.plot_push _ _ (fun ρ => Coin ρ.1.2 ρ.2) _ _ (fun i => Stamp.ofNum (q4 (ieval q8 i)) (q9 i)) q20 q73 :);
                                                                                  have q76 := (@Transfer.Prog.plot_push _ _ q75 _ _ (fun i => Stamp.batch (Stamp.ofNum (q4 (ieval q8 i)) (q9 i))) q20
                                                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q23 q74) :); have q77 := (Transfer.Prog.plot_readProp _ (fun ρ => SlotList.All ρ.2.l
                                                                                  (Catalog.Tok.Fits ρ.1.1.2.s.M)) q76 :); have q78 := (@Plot.app _ _ _ _ _ _ _ _ (legal_and q7) (fun i => Stamp.Fits (Stamp.ofNum (q4 (ieval q8 i))
                                                                                  (q9 i))) q77 :); have q79 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q7 :); have q82 := (fun (q80 : Obj.El q7.obj) =>
                                                                                  @Batch.depth._proof_1 z (q4 (ieval q8 q80)) (Stamp.batch (Stamp.ofNum (q4 (ieval q8 q80)) (q9 q80))) :); have q83 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                                                  ℝ) _ _ (fun i => Stamp.depth (Stamp.ofNum (q4 (ieval q8 i)) (q9 i))) q79 (@Transfer.Prog.plot_read _ _ _ _ _ _ q82 q76) :); have q84 := (@legal_auto _ _ _
                                                                                  (instAllLegalEl (fixed ℝ)) q14 q7 :); have q85 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q83 q84) :);
                                                                                  have q86 := (Plot.app (@Stamp.legal_pad z q7) (Plot.app (Plot.asLegal q6 q7) q11) :); have q87 := (@plot_ite _ _ _ _ (fun i => Stamp.Valid q14 (Stamp.ofNum
                                                                                  (q4 (ieval q8 i)) (q9 i))) (fun i => propDecidable (Stamp.Valid q14 (Stamp.ofNum (q4 (ieval q8 i)) (q9 i)))) (fun i => Stamp.ofNum (q4 (ieval q8 i)) (q9 i)) _
                                                                                  (Plot.app q78 q85) q73 q86 :); have q88 := (@Transfer.Prog.plot_push _ _ (fun ρ => Coin ρ.1.2 ρ.2) _ _ (fun i => Stamp.ensure q14 (Stamp.ofNum (q4
                                                                                  (ieval q8 i)) (q9 i))) q20 q87 :); have q89 := (@Plot.app _ _ _ _ _ _ _ _ q12 (fun i => Stamp.batch (Stamp.ensure q14 (Stamp.ofNum (q4 (ieval q8 i)) (q9 i))))
                                                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q16 q88) :); have q127 := (fun (q90 : Obj.El q7.obj) => have q106 := (@Stamp.valid_ensure z (q4 (ieval q8 q90)) _
                                                                                  (_root_.id (byContradiction q105)) (Stamp.ofNum (q4 (ieval q8 q90)) (q9 q90)) :); (Stamp.Valid.ready q106 (_root_.id (byContradiction q125)) :) :);
                                                                                  (@Plot.app _ _ _ _ _ _ _ _ q89 q127 (@plot_proof q7 _ q127) :) :); (@plot_fun q2 (fun i => Obj.El (fixed ℕ)) (fun i x => q130.Zone (q4 i)) (internalSpace Dyn)
                                                                                  ((C z).zoneSpace) (fun i => instLawElInternalSpaceDyn (fixed ℕ)) (fun i x => q130.zoneLaw (q4 i)) (fun i i_1 => let d := q14; Batch.zone (Stamp.batch
                                                                                  (Stamp.ensure d (Stamp.ofNum (q4 i) i_1))) (q135 (q4 i) i_1)) q129 :) :);
                                                                                  (@plot_fun q1 (fun i => q5.Wire) (fun i x => Obj.El (fixed ℕ) → q130.Zone x) (internalSpace Dyn) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@HX.zoneSpace
                                                                                     (Input.G z) (Input.sig z) (C z))) (fun i => instLawSubtype fun a => Input.Active z a) (fun i x => instLawForallHom) (fun i a i_1 => let d := q14;
                                                                                     Batch.zone (Stamp.batch (Stamp.ensure d (Stamp.ofNum a i_1))) (q135 a i_1)) q137 :))

/-- All zone plots at high enough standard multiplier. -/
theorem enum_all {P : Probe} {a : P → z.sig.Wire} (ha : Legal a)
    {U : ∀ p, (C z).Zone (a p)} (hu : Legal U) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ i : P ⟶ᵢ ℕˢ, ∀ p, browse z n (a p) (i p) = U p := by
  obtain ⟨s,h,hs,rfl⟩ := present_stamp ha hu
  obtain ⟨N,k⟩ := Stamp.bound ha hs h
  refine ⟨N,fun n hn => ⟨opack (fun p => (s p).number),fun p => ?_⟩⟩
  have v := Stamp.valid (h p) ((k p).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by (set_option backward.isDefEq.respectTransparency false in
                                                         have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                         have q4 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) z.A) (Tropic.fork q3 1 (fun h => z.A) fun h =>
                                                           Tropic.Step.one q3) }) 0 (Tropic.Op.sub q3 (Tropic.Step.one q3) z.A) 7 rfl rfl
                                                         have q5 := @Iff.mp (1 ≤ z.A) (Tropic.Good q3 true true (Tropic.Op.sub q3 (Tropic.Step.one q3) z.A)) (Tropic.Op.leSub q3 (Tropic.Step.one q3) z.A) (And.left (Input.age_size z))
                                                         have q6 := Tropic.Lin.ofGood _ _ _ (Tropic.Step.one q3) _ _ _ q4 q5
                                                         have q7 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) z.A) (Tropic.fork q3 1 (fun h => z.A) fun h =>
                                                           Tropic.Step.one q3) }) 1 z.A 7 rfl rfl
                                                         have q12 := fun (q1 : ¬0 ≤ z.A) => have q8 := (Tropic.Lin.ofGood _ _ true (Tropic.Step.one q3) true _ _ q7 (Tropic.Step.sign_cover q3 z.A q1) :); have q9 := (Tropic.Lin.plus _ _ _ _
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q8 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q6 :); have q10 := (Tropic.Lin.plus _ _ _ _ _
                                                           (@Tropic.Lin.ofZero _ _ _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl)
                                                           (@Tropic.Op.subRow _ _ _))) _ q9 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ q10 0 (@Tropic.checked q3 _ _ 7 rfl rfl) (Tropic.Step.pos_one q3) :)
                                                         exact byContradiction q12))))
  rw [opack_apply (by exact fun I => plot_fun fun J r x a_1 => Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Coin ρ.1.2 ρ.2) (fun ρ => ℕ) (fun ρ => (Stamp.encode ρ.1.1.2 ρ.1.2) ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Coin ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
    (fixed Frame) Transfer.Prog.empty z.2) J) (plot_val (Plot.app (ha J) a_1))) (Plot.app (hs J) a_1)))]
  simp [browse,Stamp.ensure,v]
