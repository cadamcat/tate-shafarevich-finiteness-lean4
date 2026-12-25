-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.HX.ZoneImage
public import OAI.NumberTheory.EllipticRank.Flux.Master
public import OAI.NumberTheory.EllipticRank.Flux.Pool

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

namespace Quote
variable (F : Frame) {a b c : Shape F.g}

abbrev keys (y : Bundle F.C b) := y.l.slot ∘ (Fintype.equivFin y.l.I).symm
abbrev list (y : Bundle F.C b) := SlotList.ofFamily (keys F y)
abbrev pack (y : Bundle F.C b) := (list F y).wrap F.C

abbrev fog (y : Bundle F.C b) := (list F y).bundle F.C

def packIso (y : Bundle F.C b) : b.Iso (fog F y) :=
  y.coords.trans <| LinearEquiv.piCongrLeft' F.g.𝕜
    (fun i => (F.C.shape (y.l.slot i)).Sig) (Fintype.equivFin y.l.I)

theorem projects (y : Bundle F.C b) : Projects y (pack F y) (packIso F y).toLinearMap :=
  ⟨(Fintype.equivFin y.l.I).symm.toEmbedding, fun _ => rfl,fun _ _ => rfl⟩

variable (y : Bundle F.C b) (test : F.roll.Ω → (a.prod b).Hom c)

/-- Test on normalized input and output shapes and packed fog (ore). -/
def packed (i : F.roll.Ω) : (a.code.shape.prod (fog F y)).Hom c.code.shape :=
  c.codeIso.toLinearMap.comp ((test i).comp
    ((a.codeIso.prodCongr (packIso F y)).symm.toLinearMap))

/-- Quote by choosing Posted for normalized inputs. -/
def bid : ℝ := Classical.epsilon (Posted F (pack F y) (packed F y test))

theorem posted_bid {book} (rich : Inv.Palette.Rich F.extra book)
    (ha : a.vol ≤ F.s.G) (hb : b.vol ≤ F.s.G) (hc : c.vol ≤ F.s.G)
    (hs : (y.l.size : ℝ) ≤ F.s.G) (he : ∀ i, book (y.l.slot i)) :
    Posted F (pack F y) (packed F y test) (bid F y test) := by
  apply Classical.epsilon_spec
  apply posted_of_richAt
  exact rich a.code (fun _ => c.code) _ (keys F y) (by simpa)
    ((Shape.vol_eq_of_iso (packIso F y)).symm.le.trans hb)
    (fun _ => by simpa) (by exact_mod_cast hs) (fun i => he _) _

end Quote

namespace Quote
variable {a b c : z.Reg}

set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod Input.pair Input.pairShape Input.reg

abbrev codeReg (a : z.Reg) : z.Reg :=
  ⟨(Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (fun ρ => Shape.Code.shape (Shape.code (delta% ρ.2))) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape
    (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) (Input.shapes z) (by
       (set_option backward.isDefEq.respectTransparency false in
        have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
          (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
          have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q7 :); have q10 := (@Transfer.Prog.fits q4.stage
          ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (fun ρ => Shape.Code.shape (Shape.code ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) (Input.shapes z) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q8 q9 :); (Transfer.doneBase q4.stage _ q10 :) :);
          (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q11 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q13 :)
        exact Transfer.doneClose _ _ q15))), by
    have : z.vol ((Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (fun ρ => Shape.Code.shape (Shape.code (delta% ρ.2))) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
      (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) (Input.shapes z) (by
                      (set_option backward.isDefEq.respectTransparency false in
                       have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
                         (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                         have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q7 :);
                         have q10 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (fun ρ => Shape.Code.shape (Shape.code ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
                         Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) (Input.shapes z) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q8 q9 :);
                         (Transfer.doneBase q4.stage _ q10 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                         (@Transfer.Prog.models_empty q1) q3)) q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q13 :)
                       exact Transfer.doneClose _ _ q15)))) = z.sz a := by (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g), Shape.vol (Shape.Code.shape (Shape.code capture_1)) = Shape.vol capture_1 from (by
                                                                               set_option backward.isDefEq.respectTransparency false in
                                                                               let q7 := Input.shapes z
                                                                               let q8 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                                                 (fixed Frame) Transfer.Prog.empty z.f) a.val
                                                                               have q23 := fun (q9 : ShelfModel.Stage) => have q21 := (fun (q10 : ShelfModel.Sample → Frame) (q11 : Rep q9 z.f q10) => have q19 := (fun (q12 : Reidx q9)
                                                                                 (q13 : (i : ShelfModel.Sample) → Shape (q10 (q12.run i)).g) (q14 : Rep q12.stage a.val q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                                                 (fixed Frame) _ z.f _ (fun i => q10 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q11 q12) :); have q16 := (Transfer.Prog.models_push _
                                                                                 (fun ρ => Shape ρ.2.g) q7 _ a.val _ q13 q15 q14 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q15 :);
                                                                                 have q18 := (@Transfer.Prog.fits q12.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (fun ρ => Shape.Code.shape
                                                                                 (Shape.code ρ.2)) q8 q7 (fun i => ⟨⟨PUnit.unit, q10 (q12.run i)⟩, q13 i⟩) q16 q17 :); (Transfer.doneBase q12.stage _ q18 :) :); (Transfer.discharge _ _ q7 _ _
                                                                                 (@Transfer.Prog.rep_readType q9 _ _ _ _ (@Transfer.Prog.models_push q9 (PUnit.{1}) _ _ _ z.f _ q10 (@Transfer.Prog.models_empty q9) q11)) q19 :) :);
                                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 (Type 2) Frame) q21 :)
                                                                               have q24 := Transfer.doneClose _ _ q23
                                                                               let q25 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (fun ρ => Shape.Code.shape (Shape.code ρ.2)) q8 q7 q24
                                                                               have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q36 := (fun (q4 : Reidx q1)
                                                                                 (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                                                 (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                 Shape ρ.2.g) q7 _ a.val _ q5 q26 q6 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q25 _ (fun i => Shape.Code.shape (Shape.code
                                                                                 (q5 i))) q26 (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q27) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z q25) _ q28 :);
                                                                                 have q30 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ q5 q26 q6 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                 (Input.vol._proof_1 z a.val) _ q30 :); have q32 := (Transfer.tr_eq _ _ (Input.vol z q25) (Input.sz z a) _ _ q29 q31 :); have q34 := (fun
                                                                                 (q33 : ShelfModel.Sample) => q0 (q2 (q4.run q33)) (q5 q33) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q32 q34) :) :);
                                                                                 (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                                                                 (@Transfer.Prog.models_empty q1) q3)) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q38 :)
                                                                               exact Transfer.doneClose _ _ q40); intro capture capture); simp
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val
     have q17 := fun (q3 : ShelfModel.Stage) => have q15 := (fun (q4 : ShelfModel.Sample → Frame) (q5 : Rep q3 z.f q4) => have q13 := (fun (q6 : Reidx q3) (q7 : (i : ShelfModel.Sample) → Shape (q4 (q6.run i)).g)
       (q8 : Rep q6.stage a.val q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q4 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q5 q6) :);
       have q10 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q7 q9 q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q9 :); have q12 := (@Transfer.Prog.fits q6.stage
       ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (fun ρ => Shape.Code.shape (Shape.code ρ.2)) q2 (Input.shapes z) (fun i => ⟨⟨PUnit.unit, q4 (q6.run i)⟩, q7 i⟩) q10 q11 :);
       (Transfer.doneBase q6.stage _ q12 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q3 _ _ _ _ (@Transfer.Prog.models_push q3 (PUnit.{1}) _ _ _ z.f _ q4 (@Transfer.Prog.models_empty q3) q5)) q13 :) :);
       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q3 (Type 2) Frame) q15 :)
     have q18 := Transfer.doneClose _ _ q17
     let q19 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (fun ρ => Shape.Code.shape (Shape.code ρ.2)) q2 (Input.shapes z) q18
     have q21 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q22 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q21 }
     let q23 := Tropic.Step.one q22
     have q25 := fun (q20 : Tropic.Good q22 false false q23) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q20)
     let q27 := Input.vol z q19
     let q28 := Tropic.Op.sub q22 q27 (Input.sz z a)
     let q29 : (Tropic.Basis q22) := { base := 7, env := Tropic.fork q22 1 (Tropic.fork q22 0 (fun h => q23) fun h => q27) (Tropic.fork q22 2 (fun h => Input.sz z a) fun h => q28) }
     have q30 := Tropic.spot_intro q22 q29 2 (Input.sz z a) 7 rfl rfl
     have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q22 q29 3 q28 7 rfl rfl) _ _ q30 _ _ (Tropic.spot_intro q22 q29 1 q27 7 rfl rfl) (Tropic.Op.subRow q22 q27 (Input.sz z a))
     have q32 := Tropic.Lin.ofZero _ _ false q27 _ (Tropic.Lin.rzNeg _ _ _ q31)
     have q33 := @Iff.mp _ (Tropic.Good q22 false false q28) (Tropic.Op.eqSub q22 q27 (Input.sz z a)) this
     have q34 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q22 q29 3 q28 7 rfl rfl) q33
     have q41 := Tropic.checked q22 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
     have q43 := fun (q1 : ¬Input.Active z q19) => have q37 := (fun (q26 : ¬Tropic.Cmp q22 (Tropic.Step.two q22) q27 (Input.sz z a)) => have q35 := (Tropic.Lin.plus q22 q29 false q27 (Tropic.Pack.spot (Nat.pow 7 2))
       (Tropic.Lin.ofSmall _ _ false _ false _ _ q30 q26) (Tropic.Pack.spot (Nat.pow 7 3)) q34 :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q22 _ 1 q27 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q32 _ q35) 0
       (@Tropic.checked q22 q29 _ 7 rfl rfl) (Tropic.Step.cmp_z q22 (Scale.v z.G) q27 q23 q1) :) :); have q38 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) (Tropic.Step.cmp_z q22 (Scale.v z.G) q27 q23 q1) :);
       have q39 := (Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ (Tropic.spot_intro q22 q29 0 q23 7 rfl rfl) (And.right (Input.sz_mod z a)) q38 (Tropic.Mag.rootMark q22 (Scale.v z.G)) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q22 q29 1 q27 7 rfl rfl) _ _ q30 (Classical.byContradiction q37) (Tropic.Step.cmp_z q22 (Scale.v z.G) q27 q23 q1) (Tropic.Mag.twoMark q22 (Scale.v z.G)) :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q22 q29 0 q23 7 rfl rfl) _ _ (Tropic.spot_intro q22 q29 1 q27 7 rfl rfl) q1 q25 _ (Tropic.Mag.plus _ _ _ _ q39 _ q40) q41 :); (Tropic.Mag.finish _ _ q42 :)
     exact Classical.byContradiction q43)⟩

def encode (a : z.Reg) : z.knobs.Arr a (codeReg a) :=
  Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => (delta% ρ.2).Sig →ₗ[Grid.𝕜 (delta% (delta% ρ.1).2).g] (Shape.Code.shape (Shape.code (delta% ρ.2))).Sig) (fun ρ => (Shape.codeIso
    (delta% ρ.2)).toLinearMap) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1))
    (Input.Map z a (codeReg a)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q21 := fun (q7 : ShelfModel.Stage) => have q19 := (fun (q8 : ShelfModel.Sample → Frame) (q9 : Rep q7 z.f q8) => have q17 := (fun (q10 : Reidx q7) (q11 : (i : ShelfModel.Sample) → Shape (q8 (q10.run i)).g)
         (q12 : Rep q10.stage a.val q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q8 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q9 q10) :);
         have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q11 q13 q12 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q13 :); have q16 := (@Transfer.Prog.fits q10.stage
         ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (fun ρ => Shape.Code.shape (Shape.code ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) (Input.shapes z) (fun i => ⟨⟨PUnit.unit, q8 (q10.run i)⟩, q11 i⟩) q14 q15 :); (Transfer.doneBase q10.stage _ q16 :) :);
         (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q7 _ _ _ _ (@Transfer.Prog.models_push q7 (PUnit.{1}) _ _ _ z.f _ q8 (@Transfer.Prog.models_empty q7) q9)) q17 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type 2) Frame) q19 :)
       have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q28 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
         (q6 : Rep q4.stage a.val q5) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q23 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q22 q6 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q21) _ q23 :); have q25 := (Transfer.Prog.models_push _
         (fun ρ => Shape ρ.1.2.g) (Input.shapes z) _ ((codeReg a).val) _ (fun i => Shape.Code.shape (Shape.code (q5 i))) q23 q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q25 :);
         have q27 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => ρ.2.Sig →ₗ[Grid.𝕜 ρ.1.2.g] (Shape.Code.shape (Shape.code ρ.2)).Sig) (fun ρ => (Shape.codeIso ρ.2).toLinearMap) (Transfer.Prog.push
         ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) (Input.Map z a (codeReg a)) (fun i => ⟨⟨PUnit.unit, q2
         (q4.run i)⟩, q5 i⟩) q23 q26 :); (Transfer.doneBase q4.stage _ q27 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
         (@Transfer.Prog.models_empty q1) q3)) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q30 :)
       exact Transfer.doneClose _ _ q32))

def decode (a : z.Reg) : z.knobs.Arr (codeReg a) a :=
  @Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) => @LinearMap (Grid.𝕜 (delta% (delta% ρ.1).2).g) (Grid.𝕜 (delta% (delta% ρ.1).2).g) _ _
    (@RingHom.id (Grid.𝕜 (delta% (delta% ρ.1).2).g) (@Semiring.toNonAssocSemiring (Grid.𝕜 (delta% (delta% ρ.1).2).g) _)) ((Shape.Code.shape (Shape.code (delta% ρ.2))).Sig) (delta% ρ.2).Sig _ _ _ _) (fun
    (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) => @LinearEquiv.toLinearMap (Grid.𝕜 (delta% (delta% ρ.1).2).g) (Grid.𝕜 (delta% (delta% ρ.1).2).g) _ _ (@RingHom.id (Grid.𝕜 (delta% (delta% ρ.1).2).g)
    (@Semiring.toNonAssocSemiring (Grid.𝕜 (delta% (delta% ρ.1).2).g) _)) (RingHom.id (Grid.𝕜 (delta% (delta% ρ.1).2).g)) (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Shape.Iso._proof_1 hpb0.fst.snd.g))) : ∀ (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g), @RingHomInvPair (Grid.𝕜 (delta% (delta% ρ.1).2).g) (Grid.𝕜 (delta% (delta% ρ.1).2).g) _ _ (@RingHom.id (Grid.𝕜 (delta% (delta% ρ.1).2).g) (@Semiring.toNonAssocSemiring (Grid.𝕜 (delta% (delta% ρ.1).2).g) _)) (@RingHom.id (Grid.𝕜 (delta% (delta% ρ.1).2).g) (@Semiring.toNonAssocSemiring (Grid.𝕜 (delta% (delta% ρ.1).2).g) _))) ρ) (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Shape.Iso._proof_1 hpb0.fst.snd.g))) : ∀ (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g), @RingHomInvPair (Grid.𝕜 (delta% (delta% ρ.1).2).g) (Grid.𝕜 (delta% (delta% ρ.1).2).g) _ _ (@RingHom.id (Grid.𝕜 (delta% (delta% ρ.1).2).g) (@Semiring.toNonAssocSemiring (Grid.𝕜 (delta% (delta% ρ.1).2).g) _)) (@RingHom.id (Grid.𝕜 (delta% (delta% ρ.1).2).g) (@Semiring.toNonAssocSemiring (Grid.𝕜 (delta% (delta% ρ.1).2).g) _))) ρ) ((Shape.Code.shape (Shape.code (delta% ρ.2))).Sig) (delta% ρ.2).Sig _ _ _ _ (LinearEquiv.symm (Shape.codeIso (delta% ρ.2)))) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) (Input.Map z (codeReg a) a) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q22 := fun (q8 : ShelfModel.Stage) => have q20 := (fun (q9 : ShelfModel.Sample → Frame) (q10 : Rep q8 z.f q9) => have q18 := (fun (q11 : Reidx q8) (q12 : (i : ShelfModel.Sample) → Shape (q9 (q11.run i)).g)
         (q13 : Rep q11.stage a.val q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q9 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q10 q11) :);
         have q15 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q12 q14 q13 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q14 :); have q17 := (@Transfer.Prog.fits q11.stage
         ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (fun ρ => Shape.Code.shape (Shape.code ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) (Input.shapes z) (fun i => ⟨⟨PUnit.unit, q9 (q11.run i)⟩, q12 i⟩) q15 q16 :); (Transfer.doneBase q11.stage _ q17 :) :);
         (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q8 _ _ _ _ (@Transfer.Prog.models_push q8 (PUnit.{1}) _ _ _ z.f _ q9 (@Transfer.Prog.models_empty q8) q10)) q18 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 (Type 2) Frame) q20 :)
       have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q29 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
         (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q23 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q23 :); have q25 := (Transfer.Prog.models_push _
         (fun ρ => Shape ρ.2.g) (Input.shapes z) _ ((codeReg a).val) _ (fun i => Shape.Code.shape (Shape.code (q5 i))) q7 q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (Input.shapes z) _ a.val _ q5 q25 q6 :);
         have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q26 :); have q28 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => (Shape.Code.shape
         (Shape.code ρ.2)).Sig →ₗ[Grid.𝕜 ρ.1.2.g] ρ.2.Sig) (fun ρ => (LinearEquiv.symm (Shape.codeIso ρ.2)).toLinearMap) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) (Input.Map z (codeReg a) a) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q23 q27 :); (Transfer.doneBase q4.stage _ q28 :) :);
         (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q29 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q31 :)
       exact Transfer.doneClose _ _ q33))

set_option maxHeartbeats 4000000 in
theorem decode_encode (a : z.Reg) : (decode a).comp (encode a) = Knobs.id _ := by
  (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g), (LinearEquiv.symm (Shape.codeIso capture_1)).toLinearMap ∘ₗ (Shape.codeIso capture_1).toLinearMap = LinearMap.id from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := Input.shapes z
      have q8 := @Input.knobs._proof_3 z a (codeReg a) a (decode a) (encode a)
      let q18 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val
      have q24 := fun (q9 : ShelfModel.Stage) => have q22 := (fun (q10 : ShelfModel.Sample → Frame) (q11 : Rep q9 z.f q10) => have q20 := (fun (q12 : Reidx q9) (q13 : (i : ShelfModel.Sample) → Shape (q10 (q12.run i)).g)
        (q14 : Rep q12.stage a.val q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q10 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q11 q12) :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ q13 q15 q14 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q15 :); have q19 := (@Transfer.Prog.fits q12.stage
        ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (fun ρ => Shape.Code.shape (Shape.code ρ.2)) q18 q7 (fun i => ⟨⟨PUnit.unit, q10 (q12.run i)⟩, q13 i⟩) q16 q17 :); (Transfer.doneBase q12.stage _ q19 :) :);
        (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q9 _ _ _ _ (@Transfer.Prog.models_push q9 (PUnit.{1}) _ _ _ z.f _ q10 (@Transfer.Prog.models_empty q9) q11)) q20 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 (Type 2) Frame) q22 :)
      have q47 := fun (q30 : ShelfModel.Stage) => have q45 := (fun (q31 : ShelfModel.Sample → Frame) (q32 : Rep q30 z.f q31) => have q43 := (fun (q33 : Reidx q30) (q34 : (i : ShelfModel.Sample) → Shape (q31 (q33.run i)).g)
        (q35 : Rep q33.stage a.val q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q31 (q33.run i)) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q32 q33) :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ q34 q36 q35 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.2.g) q7 _ ((codeReg a).val) _ (fun i => Shape.Code.shape (Shape.code (q34 i))) q36 q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ a.val _ q34 q39 q35 :);
        have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q40 :); have q42 := (@Transfer.Prog.fits q33.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => (Shape.Code.shape
        (Shape.code ρ.2)).Sig →ₗ[Grid.𝕜 ρ.1.2.g] ρ.2.Sig) (fun ρ => (LinearEquiv.symm (Shape.codeIso ρ.2)).toLinearMap) q18 (Input.Map z (codeReg a) a) (fun i => ⟨⟨PUnit.unit, q31 (q33.run i)⟩, q34 i⟩) q37 q41 :);
        (Transfer.doneBase q33.stage _ q42 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q30 _ _ _ _ (@Transfer.Prog.models_push q30 (PUnit.{1}) _ _ _ z.f _ q31 (@Transfer.Prog.models_empty q30) q32)) q43 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 (Type 2) Frame) q45 :)
      let q49 := Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 q18
        (codeReg a).val) a.val
      have q67 := fun (q51 : ShelfModel.Stage) => have q65 := (fun (q52 : ShelfModel.Sample → Frame) (q53 : Rep q51 z.f q52) => have q63 := (fun (q54 : Reidx q51) (q55 : (i : ShelfModel.Sample) → Shape (q52 (q54.run i)).g)
        (q56 : Rep q54.stage a.val q55) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q52 (q54.run i)) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx q53 q54) :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ q55 q57 q56 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.2.g) q7 _ ((codeReg a).val) _ (fun i => Shape.Code.shape (Shape.code (q55 i))) q58 q59 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q60 :); have q62 := (@Transfer.Prog.fits q54.stage
        ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => ρ.2.Sig →ₗ[Grid.𝕜 ρ.1.2.g] (Shape.Code.shape (Shape.code ρ.2)).Sig) (fun ρ => (Shape.codeIso ρ.2).toLinearMap) q18 (Input.Map z a (codeReg a)) (fun i => ⟨⟨PUnit.unit, q52
        (q54.run i)⟩, q55 i⟩) q58 q61 :); (Transfer.doneBase q54.stage _ q62 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q51 _ _ _ _ (@Transfer.Prog.models_push q51 (PUnit.{1}) _ _ _ z.f _ q52
        (@Transfer.Prog.models_empty q51) q53)) q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 (Type 2) Frame) q65 :)
      have q79 := fun (q1 : ShelfModel.Stage) => have q77 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q75 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
        (q6 : Rep q4.stage a.val q5) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ q5 q25 q6 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.2.g) q7 _ ((codeReg a).val) _ (fun i => Shape.Code.shape (Shape.code (q5 i))) q26 q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q7 _ a.val _ q5 q28 q6 :);
        have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ q26 :); have q50 := (@Transfer.Prog.models_push q4.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g)
        (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map z (codeReg a) a) q49 (decode a) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩, Shape.Code.shape (Shape.code (q5 i))⟩, q5 i⟩) (fun i => (LinearEquiv.symm (Shape.codeIso
        (q5 i))).toLinearMap) q29 q48 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q67) _ q26 :); have q69 := (@Transfer.Prog.models_push q4.stage
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map z a (codeReg a)) (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map z (codeReg a) a) q49 (decode a)) (encode a) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2
        (q4.run i)⟩, q5 i⟩, Shape.Code.shape (Shape.code (q5 i))⟩, q5 i⟩, (LinearEquiv.symm (Shape.codeIso (q5 i))).toLinearMap⟩) (fun i => (Shape.codeIso (q5 i)).toLinearMap) q50 q68 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _
        (Input.knobs._proof_1 z a) _ q26 :); have q71 := (Transfer.tr_eq _ _ (Knobs.Arr.comp (decode a) (encode a)) (@Knobs.id (Input.knobs z) a) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q69) q70 :); have q73 := (fun
        (q72 : ShelfModel.Sample) => q0 (q2 (q4.run q72)) (q5 q72) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q71 q73) :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q77 :)
      exact Transfer.doneClose _ _ q79); intro capture capture); ext; simp

set_option maxHeartbeats 4000000 in
theorem encode_decode (a : z.Reg) : (encode a).comp (decode a) = Knobs.id _ := by
  (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g), (Shape.codeIso capture_1).toLinearMap ∘ₗ (LinearEquiv.symm (Shape.codeIso capture_1)).toLinearMap = LinearMap.id from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := Input.shapes z
      let q8 := codeReg a
      have q9 := @Input.knobs._proof_3 z q8 a q8 (encode a) (decode a)
      let q20 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f
      let q21 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 q20 a.val
      have q27 := fun (q11 : ShelfModel.Stage) => have q25 := (fun (q12 : ShelfModel.Sample → Frame) (q13 : Rep q11 z.f q12) => have q23 := (fun (q14 : Reidx q11) (q15 : (i : ShelfModel.Sample) → Shape (q12 (q14.run i)).g)
        (q16 : Rep q14.stage a.val q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q12 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q13 q14) :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ q15 q17 q16 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q17 :); have q22 := (@Transfer.Prog.fits q14.stage
        ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (fun ρ => Shape.Code.shape (Shape.code ρ.2)) q21 q7 (fun i => ⟨⟨PUnit.unit, q12 (q14.run i)⟩, q15 i⟩) q18 q19 :); (Transfer.doneBase q14.stage _ q22 :) :);
        (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q11 _ _ _ _ (@Transfer.Prog.models_push q11 (PUnit.{1}) _ _ _ z.f _ q12 (@Transfer.Prog.models_empty q11) q13)) q23 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type 2) Frame) q25 :)
      have q50 := fun (q33 : ShelfModel.Stage) => have q48 := (fun (q34 : ShelfModel.Sample → Frame) (q35 : Rep q33 z.f q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q34
        (@Transfer.Prog.models_empty q33) q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q36 :); have q47 := (fun (q38 : Reidx q33) (q39 : (i : ShelfModel.Sample) → Shape (q34 (q38.run i)).g)
        (q40 : Rep q38.stage a.val q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q34 (q38.run i)) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q35 q38) :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ q39 q41 q40 :); have q43 := (@Transfer.Prog.rep_read q38.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (fun ρ =>
        Shape.Code.shape (Shape.code ρ.2)) q21 q7 (Transfer.doneClose _ _ q27) (fun i => ⟨⟨PUnit.unit, q34 (q38.run i)⟩, q39 i⟩) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ q8.val _ (fun i =>
        Shape.Code.shape (Shape.code (q39 i))) q42 q43 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q44 :); have q46 := (@Transfer.Prog.fits q38.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g)
        (fun ρ => ρ.2.Sig →ₗ[Grid.𝕜 ρ.1.2.g] (Shape.Code.shape (Shape.code ρ.2)).Sig) (fun ρ => (Shape.codeIso ρ.2).toLinearMap) q21 (Input.Map z a q8) (fun i => ⟨⟨PUnit.unit, q34 (q38.run i)⟩, q39 i⟩) q42 q45 :);
        (Transfer.doneBase q38.stage _ q46 :) :); (Transfer.discharge _ _ q7 _ _ q37 q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q33 (Type 2) Frame) q48 :)
      let q52 := Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7
        (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 q20 q8.val) a.val) q8.val
      have q72 := fun (q54 : ShelfModel.Stage) => have q70 := (fun (q55 : ShelfModel.Sample → Frame) (q56 : Rep q54 z.f q55) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q55
        (@Transfer.Prog.models_empty q54) q56 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q57 :); have q69 := (fun (q59 : Reidx q54) (q60 : (i : ShelfModel.Sample) → Shape (q55 (q59.run i)).g)
        (q61 : Rep q59.stage a.val q60) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q55 (q59.run i)) (@Transfer.Prog.models_empty q59.stage) (Rep.reidx q56 q59) :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ q60 q62 q61 :); have q64 := (@Transfer.Prog.rep_read q59.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (fun ρ =>
        Shape.Code.shape (Shape.code ρ.2)) q21 q7 (Transfer.doneClose _ _ q27) (fun i => ⟨⟨PUnit.unit, q55 (q59.run i)⟩, q60 i⟩) q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q8.val _ (fun i =>
        Shape.Code.shape (Shape.code (q60 i))) q62 q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ a.val _ q60 q65 q61 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q66 :);
        have q68 := (@Transfer.Prog.fits.{2, 0} q59.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => (Shape.Code.shape (Shape.code ρ.2)).Sig →ₗ[Grid.𝕜 ρ.1.2.g] ρ.2.Sig) (fun ρ => (LinearEquiv.symm
        (Shape.codeIso ρ.2)).toLinearMap) q21 (Input.Map z q8 a) (fun i => ⟨⟨PUnit.unit, q55 (q59.run i)⟩, q60 i⟩) q63 q67 :); (Transfer.doneBase q59.stage _ q68 :) :); (Transfer.discharge _ _ q7 _ _ q58 q69 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q54 (Type 2) Frame) q70 :)
      have q84 := fun (q1 : ShelfModel.Stage) => have q82 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q80 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
        (q6 : Rep q4.stage a.val q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ q5 q10 q6 :); have q29 := (@Transfer.Prog.rep_read q4.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (fun ρ =>
        Shape.Code.shape (Shape.code ρ.2)) q21 q7 (Transfer.doneClose _ _ q27) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ q8.val _ (fun i => Shape.Code.shape
        (Shape.code (q5 i))) q10 q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ a.val _ q5 q30 q6 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q7 _ q8.val _ (fun i =>
        Shape.Code.shape (Shape.code (q5 i))) q31 q29 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q50) _ q28 :); have q53 := (@Transfer.Prog.models_push q4.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map z a q8) q52 (encode a) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run i)⟩, Shape.Code.shape (Shape.code
        (q5 i))⟩, q5 i⟩, Shape.Code.shape (Shape.code (q5 i))⟩) (fun i => (Shape.codeIso (q5 i)).toLinearMap) q32 q51 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q72) _ q28 :);
        have q74 := (@Transfer.Prog.models_push q4.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map z q8 a)
        (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map z a q8) q52 (encode a)) (decode a) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2
        (q4.run i)⟩, Shape.Code.shape (Shape.code (q5 i))⟩, q5 i⟩, Shape.Code.shape (Shape.code (q5 i))⟩, (Shape.codeIso (q5 i)).toLinearMap⟩) (fun i => (LinearEquiv.symm (Shape.codeIso (q5 i))).toLinearMap) q53 q73 :);
        have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_1 z q8) _ q30 :); have q76 := (Transfer.tr_eq _ _ (Knobs.Arr.comp (encode a) (decode a)) (@Knobs.id (Input.knobs z) q8) _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q74) q75 :); have q78 := (fun (q77 : ShelfModel.Sample) => q0 (q2 (q4.run q77)) (q5 q77) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q76 q78) :) :); (Transfer.discharge _ _ q7 _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q82 :)
      exact Transfer.doneClose _ _ q84); intro capture capture); ext; simp

variable (y : z.Ore b) (test : z.Ω ⟶ᵢ z.Map (z.pair a b) c)

abbrev fogReg : z.Reg :=
  ⟨(Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (delta% (delta% ρ.1).2).C (delta% ρ.2)) (fun ρ => Shape (delta% (delta% (delta% ρ.1).1).2).g) (fun ρ => fog (delta% (delta% (delta% ρ.1).1).2)
    (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle (delta% (delta% ρ.1).2).C (delta% ρ.2)) (Input.Ore z b) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape
    (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% b.1)) y) (Input.shapes z) (by
       (set_option backward.isDefEq.respectTransparency false in
        have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q20 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
          (q6 : Rep q4.stage b.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
          have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ b.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q8 :); have q18 := (fun (q10 : Reidx q4.stage)
          (q11 : (i : ShelfModel.Sample) → Bundle (q2 (q4.run (q10.run i))).C (q5 (q10.run i))) (q12 : Rep q10.stage y q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
          (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ b.val _ (fun i => q5 (q10.run i)) q13
          (@Rep.reidx _ _ _ b.val q5 q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z b) _ y _ q11 q14 q12 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q13 :);
          have q17 := (@Transfer.Prog.fits q10.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ => Shape ρ.1.1.2.g) (fun ρ => fog ρ.1.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z b) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
          (fixed Frame) Transfer.Prog.empty z.f) b.val) y) (Input.shapes z) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run i))⟩, q5 (q10.run i)⟩, q11 i⟩) q15 q16 :); (Transfer.doneBase q10.stage _ q17 :) :); (Transfer.discharge _ _
          (Input.Ore z b) _ _ q9 q18 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q20 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q22 :)
        exact Transfer.doneClose _ _ q24))), by
    have : z.vol ((Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (delta% (delta% ρ.1).2).C (delta% ρ.2)) (fun ρ => Shape (delta% (delta% (delta% ρ.1).1).2).g) (fun ρ => fog
      (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle (delta% (delta% ρ.1).2).C (delta% ρ.2)) (Input.Ore z b) (Transfer.Prog.push
      ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% b.1)) y) (Input.shapes z) (by
                      (set_option backward.isDefEq.respectTransparency false in
                       have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q20 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
                         (q6 : Rep q4.stage b.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                         have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ b.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q8 :); have q18 := (fun
                         (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (q2 (q4.run (q10.run i))).C (q5 (q10.run i))) (q12 : Rep q10.stage y q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                         (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g)
                         (Input.shapes z) _ b.val _ (fun i => q5 (q10.run i)) q13 (@Rep.reidx _ _ _ b.val q5 q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z b) _ y _ q11 q14 q12 :);
                         have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q13 :); have q17 := (@Transfer.Prog.fits q10.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ =>
                         Shape ρ.1.1.2.g) (fun ρ => fog ρ.1.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z b) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
                         Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) b.val) y) (Input.shapes z) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run i))⟩, q5
                         (q10.run i)⟩, q11 i⟩) q15 q16 :); (Transfer.doneBase q10.stage _ q17 :) :); (Transfer.discharge _ _ (Input.Ore z b) _ _ q9 q18 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _
                         (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q20 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q22 :)
                       exact Transfer.doneClose _ _ q24)))) = z.sz b := by
      (suffices q0 : ∀ (F : Frame) (capture : Shape F.g) (y : Bundle F.C capture), Shape.vol (fog F y) = Shape.vol capture from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := fixed Frame
          let q10 := Input.shapes z
          let q17 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z b) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10
            (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) b.val) y
          have q41 := fun (q18 : ShelfModel.Stage) => have q39 := (fun (q19 : ShelfModel.Sample → Frame) (q20 : Rep q18 z.f q19) => have q37 := (fun (q21 : Reidx q18) (q22 : (i : ShelfModel.Sample) → Shape (q19 (q21.run i)).g)
            (q23 : Rep q21.stage b.val q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q19 (q21.run i)) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q20 q21) :);
            have q25 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ b.val _ q22 q24 q23 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q25 :); have q35 := (fun (q27 : Reidx q21.stage)
            (q28 : (i : ShelfModel.Sample) → Bundle (q19 (q21.run (q27.run i))).C (q22 (q27.run i))) (q29 : Rep q27.stage y q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q19 (q21.run (q27.run i)))
            (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx q20 q21) q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ b.val _ (fun i => q22 (q27.run i)) q30
            (@Rep.reidx _ q10 _ b.val q22 q23 q27) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z b) _ y _ q28 q31 q29 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q30 :);
            have q34 := (@Transfer.Prog.fits q27.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ => Shape ρ.1.1.2.g) (fun ρ => fog ρ.1.1.2 ρ.2) q17 q10 (fun i => ⟨⟨⟨PUnit.unit, q19 (q21.run
            (q27.run i))⟩, q22 (q27.run i)⟩, q28 i⟩) q32 q33 :); (Transfer.doneBase q27.stage _ q34 :) :); (Transfer.discharge _ _ (Input.Ore z b) _ _ q26 q35 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q18 _ _ _ _
            (@Transfer.Prog.models_push q18 (PUnit.{1}) _ q4 _ z.f _ q19 (@Transfer.Prog.models_empty q18) q20)) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type 2) Frame) q39 :)
          have q42 := Transfer.doneClose _ _ q41
          let q43 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ => Shape ρ.1.1.2.g) (fun ρ => fog ρ.1.1.2 ρ.2) q17 q10 q42
          have q62 := fun (q1 : ShelfModel.Stage) => have q60 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q58 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
            have q56 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q7.run i))).g) (q9 : Rep q7.stage b.val q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run
            (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ b.val _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _
            (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q12 :); have q54 := (fun (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → Bundle (q2 (q5.run (q7.run (q14.run i)))).C (q8 (q14.run i))) (q16 : Rep q14.stage y q15) =>
            have q44 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q14) :);
            have q45 := (Transfer.Prog.rep_read _ _ _ _ _ q42 _ (@Transfer.Prog.models_push _ _ _ _ _ y _ q15 (@Transfer.Prog.models_push _ _ _ q10 _ b.val _ _ q44 (@Rep.reidx _ q10 _ b.val q8 q9 q14)) q16) :);
            have q46 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ q43 _ (fun i => fog (q2 (q5.run (q7.run (q14.run i)))) (q15 i)) q44 q45 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z q43) _ q46 :);
            have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z b.val) _ (@Transfer.Prog.models_push _ _ _ q10 _ _ _ _ q44 (@Rep.reidx _ q10 _ b.val q8 q9 q14)) :); have q49 := (Transfer.tr_eq _ _ (Input.vol z q43)
            (Input.sz z b) _ _ q47 q48 :); have q52 := (fun (q50 : ShelfModel.Sample) => q0 (q2 (q5.run (q7.run (q14.run q50)))) (q8 (q14.run q50)) (q15 q50) :); (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q49 q52) :) :);
            (Transfer.discharge _ _ (Input.Ore z b) _ _ q13 q54 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _)
            (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q56 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q60 :)
          exact Transfer.doneClose _ _ q62); clear y; intro F capture y); exact Shape.vol_eq_of_iso (packIso F y).symm
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Input.shapes z
     let q3 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z b) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q2 (Transfer.Prog.push PUnit.{1} (fun ρ =>
       Frame) (fixed Frame) Transfer.Prog.empty z.f) b.val) y
     have q27 := fun (q4 : ShelfModel.Stage) => have q25 := (fun (q5 : ShelfModel.Sample → Frame) (q6 : Rep q4 z.f q5) => have q23 := (fun (q7 : Reidx q4) (q8 : (i : ShelfModel.Sample) → Shape (q5 (q7.run i)).g)
       (q9 : Rep q7.stage b.val q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q5 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q6 q7) :);
       have q11 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q2 _ b.val _ q8 q10 q9 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q11 :); have q21 := (fun (q13 : Reidx q7.stage)
       (q14 : (i : ShelfModel.Sample) → Bundle (q5 (q7.run (q13.run i))).C (q8 (q13.run i))) (q15 : Rep q13.stage y q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q5 (q7.run (q13.run i)))
       (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q6 q7) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q2 _ b.val _ (fun i => q8 (q13.run i)) q16 (@Rep.reidx _ q2 _ b.val q8 q9 q13) :);
       have q18 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z b) _ y _ q14 q17 q15 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q16 :); have q20 := (@Transfer.Prog.fits q13.stage
       ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ => Shape ρ.1.1.2.g) (fun ρ => fog ρ.1.1.2 ρ.2) q3 q2 (fun i => ⟨⟨⟨PUnit.unit, q5 (q7.run (q13.run i))⟩, q8 (q13.run i)⟩, q14 i⟩) q18 q19 :);
       (Transfer.doneBase q13.stage _ q20 :) :); (Transfer.discharge _ _ (Input.Ore z b) _ _ q12 q21 :) :); (Transfer.discharge _ _ q2 _ _ (@Transfer.Prog.rep_readType q4 _ _ _ _ (@Transfer.Prog.models_push q4 (PUnit.{1}) _ _ _ z.f _ q5
       (@Transfer.Prog.models_empty q4) q6)) q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 (Type 2) Frame) q25 :)
     have q28 := Transfer.doneClose _ _ q27
     let q29 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ => Shape ρ.1.1.2.g) (fun ρ => fog ρ.1.1.2 ρ.2) q3 q2 q28
     have q31 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q32 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q31 }
     let q33 := Tropic.Step.one q32
     have q35 := fun (q30 : Tropic.Good q32 false false q33) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q30)
     let q37 := Input.vol z q29
     let q38 := Tropic.Op.sub q32 q37 (Input.sz z b)
     let q39 : (Tropic.Basis q32) := { base := 7, env := Tropic.fork q32 1 (Tropic.fork q32 0 (fun h => q33) fun h => q37) (Tropic.fork q32 2 (fun h => Input.sz z b) fun h => q38) }
     have q40 := Tropic.spot_intro q32 q39 2 (Input.sz z b) 7 rfl rfl
     have q41 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q32 q39 3 q38 7 rfl rfl) _ _ q40 _ _ (Tropic.spot_intro q32 q39 1 q37 7 rfl rfl) (Tropic.Op.subRow q32 q37 (Input.sz z b))
     have q42 := Tropic.Lin.ofZero _ _ false q37 _ (Tropic.Lin.rzNeg _ _ _ q41)
     have q43 := @Iff.mp _ (Tropic.Good q32 false false q38) (Tropic.Op.eqSub q32 q37 (Input.sz z b)) this
     have q44 := Tropic.Lin.ofGood _ _ _ q37 _ _ _ (Tropic.spot_intro q32 q39 3 q38 7 rfl rfl) q43
     have q51 := Tropic.checked q32 q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
     have q53 := fun (q1 : ¬Input.Active z q29) => have q47 := (fun (q36 : ¬Tropic.Cmp q32 (Tropic.Step.two q32) q37 (Input.sz z b)) => have q45 := (Tropic.Lin.plus q32 q39 false q37 (Tropic.Pack.spot (Nat.pow 7 2))
       (Tropic.Lin.ofSmall _ _ false _ false _ _ q40 q36) (Tropic.Pack.spot (Nat.pow 7 3)) q44 :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q32 _ 1 q37 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q42 _ q45) 0
       (@Tropic.checked q32 q39 _ 7 rfl rfl) (Tropic.Step.cmp_z q32 (Scale.v z.G) q37 q33 q1) :) :); have q48 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) (Tropic.Step.cmp_z q32 (Scale.v z.G) q37 q33 q1) :);
       have q49 := (Tropic.Mag.weak _ _ _ _ _ _ q40 _ _ (Tropic.spot_intro q32 q39 0 q33 7 rfl rfl) (And.right (Input.sz_mod z b)) q48 (Tropic.Mag.rootMark q32 (Scale.v z.G)) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q32 q39 1 q37 7 rfl rfl) _ _ q40 (Classical.byContradiction q47) (Tropic.Step.cmp_z q32 (Scale.v z.G) q37 q33 q1) (Tropic.Mag.twoMark q32 (Scale.v z.G)) :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q32 q39 0 q33 7 rfl rfl) _ _ (Tropic.spot_intro q32 q39 1 q37 7 rfl rfl) q1 q35 _ (Tropic.Mag.plus _ _ _ _ q49 _ q50) q51 :); (Tropic.Mag.finish _ _ q52 :)
     exact Classical.byContradiction q53)⟩

def fogEncode : z.knobs.Arr b (fogReg y) :=
  @Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (delta% (delta% ρ.1).2).C (delta% ρ.2)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (delta% (delta% ρ.1).2).C
    (delta% ρ.2)) => @LinearMap (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g) (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g) _ _ (RingHom.id (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g)) (delta% (delta% ρ.1).2).Sig ((fog
    (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)).Sig) _ ((fog (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)).add.toAddCommMonoid) _ ((fog (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)).mod)) (fun ρ => (packIso
    (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)).toLinearMap) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle (delta% (delta% ρ.1).2).C (delta% ρ.2)) (Input.Ore z b) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% b.1)) y) (Input.Map z b (fogReg y)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q7 := Input.shapes z
       let q33 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z b) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ =>
         Frame) (fixed Frame) Transfer.Prog.empty z.f) b.val) y
       have q41 := fun (q17 : ShelfModel.Stage) => have q39 := (fun (q18 : ShelfModel.Sample → Frame) (q19 : Rep q17 z.f q18) => have q37 := (fun (q20 : Reidx q17) (q21 : (i : ShelfModel.Sample) → Shape (q18 (q20.run i)).g)
         (q22 : Rep q20.stage b.val q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q18 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q19 q20) :);
         have q24 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ q21 q23 q22 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q24 :); have q35 := (fun (q26 : Reidx q20.stage)
         (q27 : (i : ShelfModel.Sample) → Bundle (q18 (q20.run (q26.run i))).C (q21 (q26.run i))) (q28 : Rep q26.stage y q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q18 (q20.run
         (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q19 q20) q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ (fun i => q21 (q26.run i)) q29
         (@Rep.reidx _ q7 _ b.val q21 q22 q26) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z b) _ y _ q27 q30 q28 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q29 :);
         have q34 := (@Transfer.Prog.fits q26.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ => Shape ρ.1.1.2.g) (fun ρ => fog ρ.1.1.2 ρ.2) q33 q7 (fun i => ⟨⟨⟨PUnit.unit, q18 (q20.run
         (q26.run i))⟩, q21 (q26.run i)⟩, q27 i⟩) q31 q32 :); (Transfer.doneBase q26.stage _ q34 :) :); (Transfer.discharge _ _ (Input.Ore z b) _ _ q25 q35 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q17 _ _ _ _
         (@Transfer.Prog.models_push q17 (PUnit.{1}) _ _ _ z.f _ q18 (@Transfer.Prog.models_empty q17) q19)) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type 2) Frame) q39 :)
       have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q48 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
         (q6 : Rep q4.stage b.val q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q9 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q9 :); have q46 := (fun (q11 : Reidx q4.stage)
         (q12 : (i : ShelfModel.Sample) → Bundle (q2 (q4.run (q11.run i))).C (q5 (q11.run i))) (q13 : Rep q11.stage y q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run i)))
         (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ (fun i => q5 (q11.run i)) q14 (@Rep.reidx _ q7 _ b.val q5 q6 q11) :);
         have q16 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z b) _ y _ q12 q15 q13 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ q16 :);
         have q43 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ ((fogReg y).val) _ (fun i => fog (q2 (q4.run (q11.run i))) (q12 i)) q15 q42 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Shape.Hom ρ.1.2 ρ.2) _ _ q43 :); have q45 := (@Transfer.Prog.fits q11.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ => ρ.1.2.Sig →ₗ[Grid.𝕜 ρ.1.1.2.g] (fog ρ.1.1.2 ρ.2).Sig) (fun ρ =>
         (packIso ρ.1.1.2 ρ.2).toLinearMap) q33 (Input.Map z b (fogReg y)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run i))⟩, q5 (q11.run i)⟩, q12 i⟩) q16 q44 :); (Transfer.doneBase q11.stage _ q45 :) :); (Transfer.discharge _ _
         (Input.Ore z b) _ _ q10 q46 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q48 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q50 :)
       exact Transfer.doneClose _ _ q52))

def packet : z.Ore (fogReg y) :=
  Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (delta% (delta% ρ.1).2).C (delta% ρ.2)) (fun ρ => Bundle (delta% (delta% (delta% ρ.1).1).2).C (SlotList.bundle (delta% (delta% (delta% ρ.1).1).2).C
    (list (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)))) (fun ρ => pack (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle
    (delta% (delta% ρ.1).2).C (delta% ρ.2)) (Input.Ore z b) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty
    (delta% z.2)) (delta% b.1)) y) (Input.Ore z (fogReg y)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q7 := Input.shapes z
       let q33 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z b) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ =>
         Frame) (fixed Frame) Transfer.Prog.empty z.f) b.val) y
       have q41 := fun (q17 : ShelfModel.Stage) => have q39 := (fun (q18 : ShelfModel.Sample → Frame) (q19 : Rep q17 z.f q18) => have q37 := (fun (q20 : Reidx q17) (q21 : (i : ShelfModel.Sample) → Shape (q18 (q20.run i)).g)
         (q22 : Rep q20.stage b.val q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q18 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q19 q20) :);
         have q24 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ q21 q23 q22 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q24 :); have q35 := (fun (q26 : Reidx q20.stage)
         (q27 : (i : ShelfModel.Sample) → Bundle (q18 (q20.run (q26.run i))).C (q21 (q26.run i))) (q28 : Rep q26.stage y q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q18 (q20.run
         (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q19 q20) q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ (fun i => q21 (q26.run i)) q29
         (@Rep.reidx _ q7 _ b.val q21 q22 q26) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z b) _ y _ q27 q30 q28 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q29 :);
         have q34 := (@Transfer.Prog.fits q26.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ => Shape ρ.1.1.2.g) (fun ρ => fog ρ.1.1.2 ρ.2) q33 q7 (fun i => ⟨⟨⟨PUnit.unit, q18 (q20.run
         (q26.run i))⟩, q21 (q26.run i)⟩, q27 i⟩) q31 q32 :); (Transfer.doneBase q26.stage _ q34 :) :); (Transfer.discharge _ _ (Input.Ore z b) _ _ q25 q35 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q17 _ _ _ _
         (@Transfer.Prog.models_push q17 (PUnit.{1}) _ _ _ z.f _ q18 (@Transfer.Prog.models_empty q17) q19)) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type 2) Frame) q39 :)
       have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q48 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
         (q6 : Rep q4.stage b.val q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q9 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q9 :); have q46 := (fun (q11 : Reidx q4.stage)
         (q12 : (i : ShelfModel.Sample) → Bundle (q2 (q4.run (q11.run i))).C (q5 (q11.run i))) (q13 : Rep q11.stage y q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run i)))
         (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ (fun i => q5 (q11.run i)) q14 (@Rep.reidx _ q7 _ b.val q5 q6 q11) :);
         have q16 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z b) _ y _ q12 q15 q13 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ q16 :);
         have q43 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ ((fogReg y).val) _ (fun i => fog (q2 (q4.run (q11.run i))) (q12 i)) q14 q42 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Bundle ρ.1.2.C ρ.2) _ _ q43 :); have q45 := (@Transfer.Prog.fits q11.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ => Bundle ρ.1.1.2.C (SlotList.bundle ρ.1.1.2.C (list ρ.1.1.2 ρ.2)))
         (fun ρ => pack ρ.1.1.2 ρ.2) q33 (Input.Ore z (fogReg y)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run i))⟩, q5 (q11.run i)⟩, q12 i⟩) q16 q44 :); (Transfer.doneBase q11.stage _ q45 :) :); (Transfer.discharge _ _
         (Input.Ore z b) _ _ q10 q46 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q48 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q50 :)
       exact Transfer.doneClose _ _ q52))

theorem fine_packet (hy : z.Fine y) : z.Fine (packet y) := by
  have : z.countOre (packet y) = z.countOre y := by
    (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g) (y : Bundle capture.C capture_1), Eq (α := ℝ) (Nat.cast (SlotList.size (pack capture y).l)) (Nat.cast (SlotList.size y.l)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Frame
        let q8 := Input.shapes z
        let q15 := Input.Ore z b
        let q33 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f
        let q34 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 q33 b.val) y
        have q41 := fun (q17 : ShelfModel.Stage) => have q39 := (fun (q18 : ShelfModel.Sample → Frame) (q19 : Rep q17 z.f q18) => have q37 := (fun (q20 : Reidx q17) (q21 : (i : ShelfModel.Sample) → Shape (q18 (q20.run i)).g)
          (q22 : Rep q20.stage b.val q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q18 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q19 q20) :);
          have q24 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ q21 q23 q22 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q24 :); have q36 := (fun (q26 : Reidx q20.stage)
          (q27 : (i : ShelfModel.Sample) → Bundle (q18 (q20.run (q26.run i))).C (q21 (q26.run i))) (q28 : Rep q26.stage y q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q18 (q20.run (q26.run i)))
          (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q19 q20) q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ (fun i => q21 (q26.run i)) q29 (@Rep.reidx _ q8 _ b.val q21 q22 q26) :);
          have q31 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) q15 _ y _ q27 q30 q28 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q29 :); have q35 := (@Transfer.Prog.fits q26.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ => Shape ρ.1.1.2.g) (fun ρ => fog ρ.1.1.2 ρ.2) q34 q8 (fun i => ⟨⟨⟨PUnit.unit, q18 (q20.run (q26.run i))⟩, q21 (q26.run i)⟩, q27 i⟩) q31 q32 :);
          (Transfer.doneBase q26.stage _ q35 :) :); (Transfer.discharge _ _ q15 _ _ q25 q36 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q17 _ _ _ _ (@Transfer.Prog.models_push q17 (PUnit.{1}) _ q4 _ z.f _ q18
          (@Transfer.Prog.models_empty q17) q19)) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type 2) Frame) q39 :)
        have q68 := fun (q44 : ShelfModel.Stage) => have q66 := (fun (q45 : ShelfModel.Sample → Frame) (q46 : Rep q44 z.f q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ q45
          (@Transfer.Prog.models_empty q44) q46 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q47 :); have q65 := (fun (q49 : Reidx q44) (q50 : (i : ShelfModel.Sample) → Shape (q45 (q49.run i)).g)
          (q51 : Rep q49.stage b.val q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q45 (q49.run i)) (@Transfer.Prog.models_empty q49.stage) (Rep.reidx q46 q49) :);
          have q53 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ q50 q52 q51 :); have q54 := (@Transfer.Prog.rep_readType q49.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 q33 b.val) (fun i => ⟨⟨PUnit.unit, q45 (q49.run i)⟩, q50 i⟩) q53 :); have q64 := (fun (q55 : Reidx q49.stage) (q56 : (i : ShelfModel.Sample) → Bundle (q45
          (q49.run (q55.run i))).C (q50 (q55.run i))) (q57 : Rep q55.stage y q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q45 (q49.run (q55.run i))) (@Transfer.Prog.models_empty q55.stage)
          (Rep.reidx (Rep.reidx q46 q49) q55) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ (fun i => q50 (q55.run i)) q58 (@Rep.reidx _ q8 _ b.val q50 q51 q55) :); have q60 := (Transfer.Prog.models_push _
          (fun ρ => Bundle ρ.1.2.C ρ.2) q15 _ y _ q56 q59 q57 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ ((fogReg y).val) _ (fun i => fog (q45 (q49.run (q55.run i))) (q56 i)) q58
          (@Transfer.Prog.rep_read _ _ _ _ q34 q8 (Transfer.doneClose _ _ q41) _ q60) :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q61 :); have q63 := (@Transfer.Prog.fits q55.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ => Bundle ρ.1.1.2.C (SlotList.bundle ρ.1.1.2.C (list ρ.1.1.2 ρ.2))) (fun ρ => pack ρ.1.1.2 ρ.2) q34 (Input.Ore z (fogReg y)) (fun i =>
          ⟨⟨⟨PUnit.unit, q45 (q49.run (q55.run i))⟩, q50 (q55.run i)⟩, q56 i⟩) q60 q62 :); (Transfer.doneBase q55.stage _ q63 :) :); (Transfer.discharge _ _ q15 _ _ q54 q64 :) :); (Transfer.discharge _ _ q8 _ _ q48 q65 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44 (Type 2) Frame) q66 :)
        have q83 := fun (q1 : ShelfModel.Stage) => have q81 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q79 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Shape (q2 (q5.run i)).g)
          (q7 : Rep q5.stage b.val q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.models_push _
          (fun ρ => Shape ρ.2.g) q8 _ b.val _ q6 q9 q7 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q10 :); have q78 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → Bundle (q2 (q5.run
          (q12.run i))).C (q6 (q12.run i))) (q14 : Rep q12.stage y q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx
          (Rep.reidx q3 q5) q12) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ (@Transfer.Prog.models_push _ _ _ q15 _ y _ q13 (@Transfer.Prog.models_push _ _ _ q8 q33 b.val _ _ q16
          (@Rep.reidx _ q8 _ b.val q6 q7 q12)) q14) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ ((fogReg y).val) _ (fun i => fog (q2 (q5.run (q12.run i))) (q13 i)) q16 q42 :);
          have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q68) _ (@Transfer.Prog.models_push _ _ _ q15 _ y _ q13 (@Transfer.Prog.models_push _ _ _ q8 q33 b.val _ _ q16 (@Rep.reidx _ q8 _ b.val q6 q7 q12)) q14) :);
          have q70 := (@Transfer.Prog.models_push q12.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore z (fogReg y)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 q33
          (fogReg y).val) (packet y) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q12.run i))⟩, fog (q2 (q5.run (q12.run i))) (q13 i)⟩) (fun i => pack (q2 (q5.run (q12.run i))) (q13 i)) q43 q69 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Input.countOre._proof_1 z (fogReg y) (packet y)) _ q70 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.countOre._proof_1 z b y) _ (@Transfer.Prog.models_push _ _ _ q15 _ y _ q13
          (@Transfer.Prog.models_push _ _ _ q8 q33 b.val _ _ q16 (@Rep.reidx _ q8 _ b.val q6 q7 q12)) q14) :); have q73 := (Transfer.tr_eq _ _ (Input.countOre z (packet y)) (Input.countOre z y) _ _ q71 q72 :); have q76 := (fun
          (q74 : ShelfModel.Sample) => q0 (q2 (q5.run (q12.run q74))) (q6 (q12.run q74)) (q13 q74) :); (Transfer.doneBase q12.stage _ (Transfer.finish _ _ q73 q76) :) :); (Transfer.discharge _ _ q15 _ _ q11 q78 :) :);
          (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q79 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q81 :)
        exact Transfer.doneClose _ _ q83); clear y fine_packet hy; intro capture capture y)
    simp [pack,SlotList.wrap,SlotList.size,SlotList.ofFamily]
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.one q4
   have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
   have q9 := Tropic.Op.subRow q4 (Input.countOre z (packet y)) (Input.countOre z y)
   have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Input.countOre z (packet y)) (Tropic.fork q4 2 (fun h => Input.countOre z y) fun h => Tropic.Op.sub q4 (Input.countOre z
     (packet y)) (Input.countOre z y)) }) 3 (Tropic.Op.sub q4 (Input.countOre z (packet y)) (Input.countOre z y)) 7 rfl rfl
   have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Input.countOre z (packet y)) (Tropic.fork q4 2 (fun h => Input.countOre z y) fun h => Tropic.Op.sub q4 (Input.countOre z
     (packet y)) (Input.countOre z y)) }) 2 (Input.countOre z y) 7 rfl rfl
   have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Input.countOre z (packet y)) (Tropic.fork q4 2 (fun h => Input.countOre z y) fun h => Tropic.Op.sub q4 (Input.countOre z
     (packet y)) (Input.countOre z y)) }) 1 (Input.countOre z (packet y)) 7 rfl rfl
   have q13 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 q9)
   have q14 := Tropic.Lin.ofZero _ _ false (Input.countOre z (packet y)) _ q13
   have q15 := Tropic.Op.eqSub q4 (Input.countOre z (packet y)) (Input.countOre z y)
   have q16 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Input.countOre z (packet y)) (Input.countOre z y))) q15 this
   have q17 := Tropic.Lin.ofGood _ _ _ (Input.countOre z (packet y)) _ _ _ q10 q16
   have q23 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Input.countOre z (packet y)) (Tropic.fork q4 2 (fun h => Input.countOre z y) fun h => Tropic.Op.sub q4 (Input.countOre z
     (packet y)) (Input.countOre z y)) }) 0 q5 7 rfl rfl
   have q26 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Input.countOre z (packet y)) (Tropic.fork q4 2 (fun h => Input.countOre z y) fun h => Tropic.Op.sub q4 (Input.countOre z
     (packet y)) (Input.countOre z y)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q28 := fun (q1 : ¬Input.Fine z (packet y)) => have q19 := (Tropic.Step.cmp_z q4 (Scale.v z.G) (Input.countOre z (packet y)) q5 q1 :); have q21 := (fun (q8 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) (Input.countOre z (packet y))
     (Input.countOre z y)) => have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q8) (Tropic.Pack.spot (Nat.pow 7 3)) q17 :); (Tropic.Lin.finish _ _ _ _ false _
     (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q14 _ q18) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q19 :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) q19 :);
     have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q23 hy q22 (Tropic.Mag.rootMark q4 (Scale.v z.G)) :); have q25 := (Tropic.Mag.plus _ _ _ _ q24 _ (@Tropic.Mag.weak q4 _ _ _ _ _ q12 _ _ q11 (Classical.byContradiction q21) q19
     (@Tropic.Mag.twoMark q4 _)) :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ q12 q1 q7 _ q25 q26 :); (Tropic.Mag.finish _ _ q27 :)
   exact Classical.byContradiction q28)

set_option maxHeartbeats 4000000 in
def hpacked : z.Ω ⟶ᵢ z.Map (z.pair (codeReg a) (fogReg y)) (codeReg c) :=
  Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Bundle (delta% (delta% (delta% (delta% ρ.1).1).1).2).C
    (delta% (delta% ρ.1).2)) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).roll.Ω → Shape.Hom (Shape.prod (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2))) (fun ρ =>
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).roll.Ω → Shape.Hom (Shape.prod (Shape.Code.shape (Shape.code (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2))) (fog
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% ρ.1).2))) (Shape.Code.shape (Shape.code (delta% (delta% (delta% ρ.1).1).2)))) (fun ρ => packed
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape
    (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Bundle (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% (delta% ρ.1).2)) (fun ρ =>
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).roll.Ω → Shape.Hom (Shape.prod (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2)) (Arr (Input.Ω z) (Input.Map z
    (Input.pair z a b) c)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) (fun ρ => Bundle
    (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% (delta% ρ.1).2)) (Input.Ore z b) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Shape
    (delta% (delta% (delta% ρ.1).1).2).g) (Input.shapes z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (Input.shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
    (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) (delta% b.1)) (delta% c.1)) y) test) (Arr (Input.Ω z) (Input.Map z
    (Input.pair z (codeReg a) (fogReg y)) (codeReg c))) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := fixed Frame
       let q8 := Input.shapes z
       let q15 := Input.Ore z b
       let q34 := Input.Map z (Input.pair z a b) c
       let q40 := Arr (Input.Ω z) q34
       have q47 := Input.pairShape._proof_1 z ((codeReg a).val) ((fogReg y).val)
       let q57 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f
       let q58 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 q57 a.val
       have q64 := fun (q48 : ShelfModel.Stage) => have q62 := (fun (q49 : ShelfModel.Sample → Frame) (q50 : Rep q48 z.f q49) => have q60 := (fun (q51 : Reidx q48) (q52 : (i : ShelfModel.Sample) → Shape (q49 (q51.run i)).g)
         (q53 : Rep q51.stage a.val q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q49 (q51.run i)) (@Transfer.Prog.models_empty q51.stage) (Rep.reidx q50 q51) :);
         have q55 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ q52 q54 q53 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q54 :); have q59 := (@Transfer.Prog.fits q51.stage
         ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (fun ρ => Shape.Code.shape (Shape.code ρ.2)) q58 q8 (fun i => ⟨⟨PUnit.unit, q49 (q51.run i)⟩, q52 i⟩) q55 q56 :); (Transfer.doneBase q51.stage _ q59 :) :);
         (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q48 _ _ _ _ (@Transfer.Prog.models_push q48 (PUnit.{1}) _ q4 _ z.f _ q49 (@Transfer.Prog.models_empty q48) q50)) q60 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48 (Type 2) Frame) q62 :)
       have q90 := fun (q67 : ShelfModel.Stage) => have q88 := (fun (q68 : ShelfModel.Sample → Frame) (q69 : Rep q67 z.f q68) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ q68
         (@Transfer.Prog.models_empty q67) q69 :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q70 :); have q87 := (fun (q72 : Reidx q67) (q73 : (i : ShelfModel.Sample) → Shape (q68 (q72.run i)).g)
         (q74 : Rep q72.stage b.val q73) => have q75 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q68 (q72.run i)) (@Transfer.Prog.models_empty q72.stage) (Rep.reidx q69 q72) :);
         have q76 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ q73 q75 q74 :); have q77 := (@Transfer.Prog.rep_readType q72.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2)
         (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 q57 b.val) (fun i => ⟨⟨PUnit.unit, q68 (q72.run i)⟩, q73 i⟩) q76 :); have q86 := (fun (q78 : Reidx q72.stage) (q79 : (i : ShelfModel.Sample) → Bundle (q68
         (q72.run (q78.run i))).C (q73 (q78.run i))) (q80 : Rep q78.stage y q79) => have q81 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q68 (q72.run (q78.run i))) (@Transfer.Prog.models_empty q78.stage) (Rep.reidx
         (Rep.reidx q69 q72) q78) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ (fun i => q73 (q78.run i)) q81 (@Rep.reidx _ q8 _ b.val q73 q74 q78) :); have q83 := (Transfer.Prog.models_push _ (fun ρ =>
         Bundle ρ.1.2.C ρ.2) q15 _ y _ q79 q82 q80 :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q81 :); have q85 := (@Transfer.Prog.fits q78.stage
         ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ => Shape ρ.1.1.2.g) (fun ρ => fog ρ.1.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) q15
         (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 q57 b.val) y) q8 (fun i => ⟨⟨⟨PUnit.unit, q68 (q72.run (q78.run i))⟩, q73 (q78.run i)⟩, q79 i⟩) q83 q84 :); (Transfer.doneBase q78.stage _ q85 :) :);
         (Transfer.discharge _ _ q15 _ _ q77 q86 :) :); (Transfer.discharge _ _ q8 _ _ q71 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67 (Type 2) Frame) q88 :)
       have q112 := fun (q97 : ShelfModel.Stage) => have q110 := (fun (q98 : ShelfModel.Sample → Frame) (q99 : Rep q97 z.f q98) => have q100 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ q98
         (@Transfer.Prog.models_empty q97) q99 :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q100 :); have q109 := (fun (q102 : Reidx q97) (q103 : (i : ShelfModel.Sample) → Shape (q98 (q102.run i)).g)
         (q104 : Rep q102.stage c.val q103) => have q105 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q98 (q102.run i)) (@Transfer.Prog.models_empty q102.stage) (Rep.reidx q99 q102) :);
         have q106 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ c.val _ q103 q105 q104 :); have q107 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q105 :); have q108 := (@Transfer.Prog.fits.{2, 1} q102.stage
         ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (fun ρ => Shape.Code.shape (Shape.code ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 q57 c.val) q8 (fun i => ⟨⟨PUnit.unit, q98
         (q102.run i)⟩, q103 i⟩) q106 q107 :); (Transfer.doneBase q102.stage _ q108 :) :); (Transfer.discharge _ _ q8 _ _ q101 q109 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q97 (Type 2) Frame) q110 :)
       let q117 := Input.Map z (Input.pair z (codeReg a) (fogReg y)) (codeReg c)
       have q130 := fun (q1 : ShelfModel.Stage) => have q128 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q126 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Shape (q2 (q5.run i)).g)
         (q7 : Rep q5.stage b.val q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.models_push _
         (fun ρ => Shape ρ.2.g) q8 _ b.val _ q6 q9 q7 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q10 :); have q125 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → Bundle (q2 (q5.run
         (q12.run i))).C (q6 (q12.run i))) (q14 : Rep q12.stage y q13) => have q123 := (fun (q16 : Reidx q12.stage) (q17 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q12.run (q16.run i)))).g) (q18 : Rep q16.stage a.val q17) =>
         have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q12.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q16) :);
         have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q19 :); have q122 := (fun (q21 : Reidx q16.stage) (q22 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q12.run (q16.run (q21.run i))))).g)
         (q23 : Rep q21.stage c.val q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.Ω z) _ (fun i => (q2 (q5.run (q12.run (q16.run (q21.run i))))).roll.Ω)
         (@Transfer.Prog.models_empty q21.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q21.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx
         (Rep.reidx q3 q5) q12) q16) q21))) :); have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q16) q21 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q12.run (q16.run
         (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q17 (q21.run i)) q26 (Rep.reidx q18 q21) :); have q28 := (Rep.reidx
         (@Rep.reidx _ q8 _ b.val _ (@Rep.reidx _ q8 _ b.val q6 q7 q12) q16) q21 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q6 (q12.run (q16.run (q21.run i)))) q27 q28 :);
         have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ ((Input.pair z a b).val) _ (fun i => Shape.prod (q17 (q21.run i))
         (q6 (q12.run (q16.run (q21.run i))))) q26 q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ c.val _ q22 q31 q23 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q32 :);
         have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q34 _ (fun i => Shape.Hom (Shape.prod (q17 (q21.run i)) (q6 (q12.run (q16.run (q21.run i))))) (q22 i)) q24 q33 :);
         have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q121 := (fun (q37 : Reidx q21.stage) (q38 : (i : ShelfModel.Sample) → (q2 (q5.run (q12.run (q16.run (q21.run (q37.run i)))))).roll.Ω → Shape.Hom
         (Shape.prod (q17 (q21.run (q37.run i))) (q6 (q12.run (q16.run (q21.run (q37.run i)))))) (q22 (q37.run i))) (q39 : Rep q37.stage test q38) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run
         (q12.run (q16.run (q21.run (q37.run i)))))) (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ q4 _ z.f _ q25 q37) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q17 (q21.run
         (q37.run i))) q41 (Rep.reidx (Rep.reidx q18 q21) q37) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q6 (q12.run (q16.run (q21.run (q37.run i))))) q42 (Rep.reidx q28 q37) :);
         have q44 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q8 _ c.val _ (fun i => q22 (q37.run i)) q43 (@Rep.reidx _ q8 _ c.val q22 q23 q37) :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
         Bundle ρ.1.1.1.2.C ρ.1.2) q15 _ y _ (fun i => q13 (q16.run (q21.run (q37.run i)))) q44 (@Rep.reidx _ q15 _ y _ (@Rep.reidx _ q15 _ y _ (@Rep.reidx _ q15 _ y q13 q14 q16) q21) q37) :); have q46 := (Transfer.Prog.models_push _
         (fun ρ => ρ.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod ρ.1.1.1.2 ρ.1.1.2) ρ.1.2) q40 _ test _ q38 q45 q39 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q64) _ q42 :);
         have q66 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ ((codeReg a).val) _ (fun i => Shape.Code.shape (Shape.code (q17 (q21.run (q37.run i))))) q41 q65 :); have q91 := (Transfer.Prog.models_push _ (fun ρ =>
         Shape ρ.2.g) q8 _ b.val _ (fun i => q6 (q12.run (q16.run (q21.run (q37.run i))))) q41 (Rep.reidx q28 q37) :); have q92 := (Rep.reidx (@Rep.reidx _ q15 _ y _ (@Rep.reidx _ q15 _ y q13 q14 q16) q21) q37 :);
         have q93 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) q15 _ y _ (fun i => q13 (q16.run (q21.run (q37.run i)))) q91 q92 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q90) _ q93 :);
         have q95 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ ((fogReg y).val) _ (fun i => fog (q2 (q5.run (q12.run (q16.run (q21.run (q37.run i)))))) (q13 (q16.run (q21.run (q37.run i))))) q66 q94 :);
         have q96 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ ((Input.pair z (codeReg a) (fogReg y)).val) _ (fun i => Shape.prod (Shape.Code.shape (Shape.code (q17 (q21.run (q37.run i))))) (fog (q2 (q5.run (q12.run (q16.run
         (q21.run (q37.run i)))))) (q13 (q16.run (q21.run (q37.run i)))))) q41 (Transfer.Prog.rep_read _ _ _ _ _ q47 _ q95) :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q112) _
         (@Transfer.Prog.models_push _ _ _ q8 q57 c.val _ _ q41 (@Rep.reidx _ q8 _ c.val q22 q23 q37)) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ ((codeReg c).val) _ (fun i => Shape.Code.shape (Shape.code
         (q22 (q37.run i)))) q96 q113 :); have q115 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.Ω z) _ (fun i =>
         (q2 (q5.run (q12.run (q16.run (q21.run (q37.run i)))))).roll.Ω) (@Transfer.Prog.models_empty q37.stage) (@Transfer.Prog.rep_readType _ _ _ q57 _ q41) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ q117 _ (fun i => Shape.Hom (Shape.prod (Shape.Code.shape (Shape.code (q17 (q21.run (q37.run i))))) (fog (q2 (q5.run (q12.run (q16.run (q21.run (q37.run i)))))) (q13 (q16.run (q21.run (q37.run i))))))
         (Shape.Code.shape (Shape.code (q22 (q37.run i))))) q116 q115 :); have q119 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q118 :); have q120 := (@Transfer.Prog.fits q37.stage
         ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Bundle ρ.1.1.1.2.C ρ.1.2) × (ρ.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod ρ.1.1.1.2 ρ.1.1.2) ρ.1.2)) (fun ρ =>
         ρ.1.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod (Shape.Code.shape (Shape.code ρ.1.1.1.1.2)) (fog ρ.1.1.1.1.1.2 ρ.1.2)) (Shape.Code.shape (Shape.code ρ.1.1.2))) (fun ρ => packed ρ.1.1.1.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
         ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Bundle ρ.1.1.1.2.C ρ.1.2) (fun ρ => ρ.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod ρ.1.1.1.2 ρ.1.1.2) ρ.1.2) q40 (Transfer.Prog.push
         ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) q15 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ =>
         Shape ρ.1.1.2.g) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q8 q58 b.val) c.val) y) test) (Arr (Input.Ω z) q117) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q16.run (q21.run
         (q37.run i)))))⟩, q17 (q21.run (q37.run i))⟩, q6 (q12.run (q16.run (q21.run (q37.run i))))⟩, q22 (q37.run i)⟩, q13 (q16.run (q21.run (q37.run i)))⟩, q38 i⟩) q46 q119 :); (Transfer.doneBase q37.stage _ q120 :) :);
         (Transfer.discharge _ _ q40 _ _ q36 q121 :) :); (Transfer.discharge _ _ q8 _ _ q20 q122 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
         (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx q3 q5) q12))) q123 :) :); (Transfer.discharge _ _ q15 _ _ q11 q125 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
         (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q126 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q128 :)
       exact Transfer.doneClose _ _ q130))

attribute [local reducible] encode fogEncode hpacked in
set_option maxHeartbeats 4000000 in
theorem natural (i : z.Ω) :
    (encode c).comp (test i) =
      Knobs.Arr.comp (K := z.knobs) (hpacked y test i) ((encode a).prod (fogEncode y)) := by
  (suffices q0 : ∀ (F : Frame) (capture capture_1 capture_2 : Shape F.g) (test : F.roll.Ω → Shape.Hom (Shape.prod capture capture_1) capture_2) (i : F.roll.Ω)
     (y : Bundle F.C capture_1), (Shape.codeIso capture_2).toLinearMap ∘ₗ test i = packed F y test i ∘ₗ LinearMap.prod ((Shape.codeIso capture).toLinearMap ∘ₗ LinearMap.fst (Grid.𝕜 F.g) capture.Sig capture_1.Sig)
     ((packIso F y).toLinearMap ∘ₗ LinearMap.snd (Grid.𝕜 F.g) capture.Sig capture_1.Sig) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Frame
      let q10 := Input.shapes z
      let q22 := GermKit.U.standard Type
      let q30 := Input.Map z (Input.pair z a b) c
      let q36 := Arr (Input.Ω z) q30
      let q47 := Input.Ore z b
      have q48 := @Input.knobs._proof_3 z (Input.pair z a b) c (codeReg c) (encode c) (ieval test i)
      have q70 := fun (q56 : ShelfModel.Stage) => have q68 := (fun (q57 : ShelfModel.Sample → Frame) (q58 : Rep q56 z.f q57) => have q66 := (fun (q59 : Reidx q56) (q60 : (i : ShelfModel.Sample) → Shape (q57 (q59.run i)).g)
        (q61 : Rep q59.stage c.val q60) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q57 (q59.run i)) (@Transfer.Prog.models_empty q59.stage) (Rep.reidx q58 q59) :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ c.val _ q60 q62 q61 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q62 :); have q65 := (@Transfer.Prog.fits q59.stage
        ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (fun ρ => Shape.Code.shape (Shape.code ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) c.val) q10 (fun i => ⟨⟨PUnit.unit, q57 (q59.run i)⟩, q60 i⟩) q63 q64 :); (Transfer.doneBase q59.stage _ q65 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q56 _ _ _ _
        (@Transfer.Prog.models_push q56 (PUnit.{1}) _ q4 _ z.f _ q57 (@Transfer.Prog.models_empty q56) q58)) q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56 (Type 2) Frame) q68 :)
      have q90 := fun (q74 : ShelfModel.Stage) => have q88 := (fun (q75 : ShelfModel.Sample → Frame) (q76 : Rep q74 z.f q75) => have q86 := (fun (q77 : Reidx q74) (q78 : (i : ShelfModel.Sample) → Shape (q75 (q77.run i)).g)
        (q79 : Rep q77.stage c.val q78) => have q80 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q75 (q77.run i)) (@Transfer.Prog.models_empty q77.stage) (Rep.reidx q76 q77) :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ c.val _ q78 q80 q79 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q70) _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.2.g) q10 _ ((codeReg c).val) _ (fun i => Shape.Code.shape (Shape.code (q78 i))) q81 q82 :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q83 :); have q85 := (@Transfer.Prog.fits q77.stage
        ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => ρ.2.Sig →ₗ[Grid.𝕜 ρ.1.2.g] (Shape.Code.shape (Shape.code ρ.2)).Sig) (fun ρ => (Shape.codeIso ρ.2).toLinearMap) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
        Shape ρ.2.g) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) c.val) (Input.Map z c (codeReg c)) (fun i => ⟨⟨PUnit.unit, q75 (q77.run i)⟩, q78 i⟩) q81 q84 :); (Transfer.doneBase q77.stage _ q85 :) :);
        (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q74 _ _ _ _ (@Transfer.Prog.models_push q74 (PUnit.{1}) _ q4 _ z.f _ q75 (@Transfer.Prog.models_empty q74) q76)) q86 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q74 (Type 2) Frame) q88 :)
      let q101 : (Input.Reg z) := @Knobs.prod (Input.knobs z) a b
      let q102 := codeReg a
      let q103 := fogReg y
      let q104 := Input.pair z q102 q103
      let q105 := Input.Map z q104 (codeReg c)
      let q106 := hpacked y test
      let q107 := Knobs.Arr.prod (encode a) (fogEncode y)
      have q108 := @Input.knobs._proof_3 z q101 q104 (codeReg c) (ieval q106 i) q107
      have q123 := fun (q109 : ShelfModel.Stage) => have q121 := (fun (q110 : ShelfModel.Sample → Frame) (q111 : Rep q109 z.f q110) => have q119 := (fun (q112 : Reidx q109) (q113 : (i : ShelfModel.Sample) → Shape (q110 (q112.run i)).g)
        (q114 : Rep q112.stage a.val q113) => have q115 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q110 (q112.run i)) (@Transfer.Prog.models_empty q112.stage) (Rep.reidx q111 q112) :);
        have q116 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ q113 q115 q114 :); have q117 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q115 :); have q118 := (@Transfer.Prog.fits q112.stage
        ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (fun ρ => Shape.Code.shape (Shape.code ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) a.val) q10 (fun i => ⟨⟨PUnit.unit, q110 (q112.run i)⟩, q113 i⟩) q116 q117 :); (Transfer.doneBase q112.stage _ q118 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q109 _ _ _ _
        (@Transfer.Prog.models_push q109 (PUnit.{1}) _ q4 _ z.f _ q110 (@Transfer.Prog.models_empty q109) q111)) q119 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q109 (Type 2) Frame) q121 :)
      have q148 := fun (q126 : ShelfModel.Stage) => have q146 := (fun (q127 : ShelfModel.Sample → Frame) (q128 : Rep q126 z.f q127) => have q144 := (fun (q129 : Reidx q126) (q130 : (i : ShelfModel.Sample) → Shape (q127 (q129.run i)).g)
        (q131 : Rep q129.stage b.val q130) => have q132 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q127 (q129.run i)) (@Transfer.Prog.models_empty q129.stage) (Rep.reidx q128 q129) :);
        have q133 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ b.val _ q130 q132 q131 :); have q134 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q133 :); have q143 := (fun (q135 : Reidx q129.stage)
        (q136 : (i : ShelfModel.Sample) → Bundle (q127 (q129.run (q135.run i))).C (q130 (q135.run i))) (q137 : Rep q135.stage y q136) => have q138 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q127 (q129.run
        (q135.run i))) (@Transfer.Prog.models_empty q135.stage) (Rep.reidx (Rep.reidx q128 q129) q135) :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ b.val _ (fun i => q130 (q135.run i)) q138
        (@Rep.reidx _ q10 _ b.val q130 q131 q135) :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) q47 _ y _ q136 q139 q137 :); have q141 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q138 :);
        have q142 := (@Transfer.Prog.fits q135.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ => Shape ρ.1.1.2.g) (fun ρ => fog ρ.1.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) q47 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) b.val) y) q10 (fun i => ⟨⟨⟨PUnit.unit, q127 (q129.run (q135.run i))⟩, q130 (q135.run i)⟩, q136 i⟩) q140 q141 :); (Transfer.doneBase q135.stage _ q142 :) :);
        (Transfer.discharge _ _ q47 _ _ q134 q143 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q126 _ _ _ _ (@Transfer.Prog.models_push q126 (PUnit.{1}) _ q4 _ z.f _ q127
        (@Transfer.Prog.models_empty q126) q128)) q144 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q126 (Type 2) Frame) q146 :)
      let q210 := Arr (Input.Ω z) q105
      have q221 := fun (q156 : ShelfModel.Stage) => have q219 := (fun (q157 : ShelfModel.Sample → Frame) (q158 : Rep q156 z.f q157) => have q217 := (fun (q159 : Reidx q156) (q160 : (i : ShelfModel.Sample) → Shape (q157 (q159.run i)).g)
        (q161 : Rep q159.stage b.val q160) => have q162 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q157 (q159.run i)) (@Transfer.Prog.models_empty q159.stage) (Rep.reidx q158 q159) :);
        have q163 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ b.val _ q160 q162 q161 :); have q164 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q163 :); have q216 := (fun (q165 : Reidx q159.stage)
        (q166 : (i : ShelfModel.Sample) → Bundle (q157 (q159.run (q165.run i))).C (q160 (q165.run i))) (q167 : Rep q165.stage y q166) => have q214 := (fun (q168 : Reidx q165.stage) (q169 : (i : ShelfModel.Sample) → Shape (q157 (q159.run
        (q165.run (q168.run i)))).g) (q170 : Rep q168.stage a.val q169) => have q171 := (Rep.reidx (Rep.reidx (Rep.reidx q158 q159) q165) q168 :); have q172 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q157
        (q159.run (q165.run (q168.run i)))) (@Transfer.Prog.models_empty q168.stage) q171 :); have q173 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q172 :); have q213 := (fun (q174 : Reidx q168.stage)
        (q175 : (i : ShelfModel.Sample) → Shape (q157 (q159.run (q165.run (q168.run (q174.run i))))).g) (q176 : Rep q174.stage c.val q175) => have q177 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ (Input.Ω z) _ (fun i => (q157
        (q159.run (q165.run (q168.run (q174.run i))))).roll.Ω) (@Transfer.Prog.models_empty q174.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q174.stage)
        (@Rep.reidx _ q4 _ z.f _ q171 q174))) :); have q178 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q157 (q159.run (q165.run (q168.run (q174.run i))))) (@Transfer.Prog.models_empty q174.stage)
        (Rep.reidx q171 q174) :); have q179 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q169 (q174.run i)) q178 (Rep.reidx q170 q174) :); have q180 := (Rep.reidx (@Rep.reidx _ q10 _ b.val _
        (@Rep.reidx _ q10 _ b.val q160 q161 q165) q168) q174 :); have q181 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ b.val _ (fun i => q160 (q165.run (q168.run (q174.run i)))) q179 q180 :);
        have q182 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q181 :); have q183 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ ((Input.pair z a b).val) _ (fun i => Shape.prod (q169
        (q174.run i)) (q160 (q165.run (q168.run (q174.run i))))) q178 q182 :); have q184 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ c.val _ q175 q183 q176 :); have q185 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Shape.Hom ρ.1.2 ρ.2) _ _ q184 :); have q186 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ q30 _ (fun i => Shape.Hom (Shape.prod (q169 (q174.run i)) (q160 (q165.run (q168.run (q174.run i))))) (q175 i)) q177 q185 :);
        have q187 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q186 :); have q212 := (fun (q188 : Reidx q174.stage) (q189 : (i : ShelfModel.Sample) → (q157 (q159.run (q165.run (q168.run (q174.run
        (q188.run i)))))).roll.Ω → Shape.Hom (Shape.prod (q169 (q174.run (q188.run i))) (q160 (q165.run (q168.run (q174.run (q188.run i)))))) (q175 (q188.run i))) (q190 : Rep q188.stage test q189) =>
        have q191 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q157 (q159.run (q165.run (q168.run (q174.run (q188.run i)))))) (@Transfer.Prog.models_empty q188.stage) (@Rep.reidx _ q4 _ z.f _
        (Rep.reidx q171 q174) q188) :); have q192 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q169 (q174.run (q188.run i))) q191 (Rep.reidx (Rep.reidx q170 q174) q188) :);
        have q193 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ b.val _ (fun i => q160 (q165.run (q168.run (q174.run (q188.run i))))) q192 (Rep.reidx q180 q188) :); have q194 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.1.2.g) q10 _ c.val _ (fun i => q175 (q188.run i)) q193 (@Rep.reidx _ q10 _ c.val q175 q176 q188) :); have q195 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) q47 _ y _ (fun i => q166 (q168.run
        (q174.run (q188.run i)))) q194 (@Rep.reidx _ q47 _ y _ (@Rep.reidx _ q47 _ y _ (@Rep.reidx _ q47 _ y q166 q167 q168) q174) q188) :); have q196 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2.roll.Ω → Shape.Hom
        (Shape.prod ρ.1.1.1.2 ρ.1.1.2) ρ.1.2) q36 _ test _ q189 q195 q190 :); have q197 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ b.val _ (fun i => q160 (q165.run (q168.run (q174.run (q188.run i))))) q191
        (Rep.reidx q180 q188) :); have q198 := (Rep.reidx (@Rep.reidx _ q47 _ y _ (@Rep.reidx _ q47 _ y q166 q167 q168) q174) q188 :); have q199 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) q47 _ y _ (fun i => q166
        (q168.run (q174.run (q188.run i)))) q197 q198 :); have q200 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q148) _ q199 :); have q201 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ q102.val _ (fun i =>
        Shape.Code.shape (Shape.code (q169 (q174.run (q188.run i))))) q191 (@Transfer.Prog.rep_read _ _ _ _ _ q10 (Transfer.doneClose _ _ q123) _ q192) :); have q202 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ q103.val _
        (fun i => fog (q157 (q159.run (q165.run (q168.run (q174.run (q188.run i)))))) (q166 (q168.run (q174.run (q188.run i))))) q201 q200 :); have q203 := (Transfer.Prog.rep_read _ _ _ _ _
        (Input.pairShape._proof_1 z q102.val q103.val) _ q202 :); have q204 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ q104.val _ (fun i => Shape.prod (Shape.Code.shape (Shape.code (q169 (q174.run (q188.run i))))) (fog
        (q157 (q159.run (q165.run (q168.run (q174.run (q188.run i)))))) (q166 (q168.run (q174.run (q188.run i)))))) q191 q203 :); have q205 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ ((codeReg c).val) _ (fun i =>
        Shape.Code.shape (Shape.code (q175 (q188.run i)))) q204 (@Transfer.Prog.rep_read _ _ _ _ _ q10 (Transfer.doneClose _ _ q70) _ (@Transfer.Prog.models_push _ _ _ q10 _ c.val _ _ q191 (@Rep.reidx _ q10 _ c.val q175 q176 q188))) :);
        have q206 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q205 :); have q207 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ (Input.Ω z) _ (fun i => (q157 (q159.run (q165.run (q168.run (q174.run
        (q188.run i)))))).roll.Ω) (@Transfer.Prog.models_empty q188.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q191) :); have q208 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ q105 _ (fun i => Shape.Hom (Shape.prod
        (Shape.Code.shape (Shape.code (q169 (q174.run (q188.run i))))) (fog (q157 (q159.run (q165.run (q168.run (q174.run (q188.run i)))))) (q166 (q168.run (q174.run (q188.run i)))))) (Shape.Code.shape (Shape.code (q175
        (q188.run i))))) q207 q206 :); have q209 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q208 :); have q211 := (@Transfer.Prog.fits q188.stage
        ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Bundle ρ.1.1.1.2.C ρ.1.2) × (ρ.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod ρ.1.1.1.2 ρ.1.1.2) ρ.1.2)) (fun ρ =>
        ρ.1.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod (Shape.Code.shape (Shape.code ρ.1.1.1.1.2)) (fog ρ.1.1.1.1.1.2 ρ.1.2)) (Shape.Code.shape (Shape.code ρ.1.1.2))) (fun ρ => packed ρ.1.1.1.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Bundle ρ.1.1.1.2.C ρ.1.2) (fun ρ => ρ.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod ρ.1.1.1.2 ρ.1.1.2) ρ.1.2) q36 (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) q47 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ =>
        Shape ρ.1.1.2.g) q10 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) a.val) b.val) c.val) y) test) q210 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q157 (q159.run (q165.run (q168.run (q174.run (q188.run i)))))⟩, q169 (q174.run (q188.run i))⟩, q160 (q165.run (q168.run (q174.run
        (q188.run i))))⟩, q175 (q188.run i)⟩, q166 (q168.run (q174.run (q188.run i)))⟩, q189 i⟩) q196 q209 :); (Transfer.doneBase q188.stage _ q211 :) :); (Transfer.discharge _ _ q36 _ _ q187 q212 :) :);
        (Transfer.discharge _ _ q10 _ _ q173 q213 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ q4 _ z.f _ (Rep.reidx q158 q159) q165))) q214 :) :); (Transfer.discharge _ _ q47 _ _ q164 q216 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q156 _ _ _ _ (@Transfer.Prog.models_push q156
        (PUnit.{1}) _ q4 _ z.f _ q157 (@Transfer.Prog.models_empty q156) q158)) q217 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q156 (Type 2) Frame) q219 :)
      have q233 := @Input.knobs._proof_5 z q102 q103 q101 (@Knobs.Arr.comp (Input.knobs z) q101 a q102 (encode a) (@Knobs.fst (Input.knobs z) a b)) (@Knobs.Arr.comp (Input.knobs z) q101 b q103 (fogEncode y) (@Knobs.snd (Input.knobs z) a b))
      have q234 := @Input.knobs._proof_3 z q101 a q102 (encode a) (@Knobs.fst (Input.knobs z) a b)
      have q251 := fun (q235 : ShelfModel.Stage) => have q249 := (fun (q236 : ShelfModel.Sample → Frame) (q237 : Rep q235 z.f q236) => have q247 := (fun (q238 : Reidx q235) (q239 : (i : ShelfModel.Sample) → Shape (q236 (q238.run i)).g)
        (q240 : Rep q238.stage a.val q239) => have q241 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q236 (q238.run i)) (@Transfer.Prog.models_empty q238.stage) (Rep.reidx q237 q238) :);
        have q242 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ q239 q241 q240 :); have q243 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q123) _ q242 :); have q244 := (Transfer.Prog.models_push _
        (fun ρ => Shape ρ.1.2.g) q10 _ q102.val _ (fun i => Shape.Code.shape (Shape.code (q239 i))) q242 q243 :); have q245 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q244 :);
        have q246 := (@Transfer.Prog.fits q238.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => ρ.2.Sig →ₗ[Grid.𝕜 ρ.1.2.g] (Shape.Code.shape (Shape.code ρ.2)).Sig) (fun ρ => (Shape.codeIso ρ.2).toLinearMap) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) (Input.Map z a q102) (fun i => ⟨⟨PUnit.unit, q236 (q238.run i)⟩, q239 i⟩) q242 q245 :);
        (Transfer.doneBase q238.stage _ q246 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q235 _ _ _ _ (@Transfer.Prog.models_push q235 (PUnit.{1}) _ q4 _ z.f _ q236
        (@Transfer.Prog.models_empty q235) q237)) q247 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q235 (Type 2) Frame) q249 :)
      have q261 := @Input.knobs._proof_3 z q101 b q103 (fogEncode y) (@Knobs.snd (Input.knobs z) a b)
      have q285 := fun (q262 : ShelfModel.Stage) => have q283 := (fun (q263 : ShelfModel.Sample → Frame) (q264 : Rep q262 z.f q263) => have q281 := (fun (q265 : Reidx q262) (q266 : (i : ShelfModel.Sample) → Shape (q263 (q265.run i)).g)
        (q267 : Rep q265.stage b.val q266) => have q268 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q263 (q265.run i)) (@Transfer.Prog.models_empty q265.stage) (Rep.reidx q264 q265) :);
        have q269 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ b.val _ q266 q268 q267 :); have q270 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q269 :); have q280 := (fun (q271 : Reidx q265.stage)
        (q272 : (i : ShelfModel.Sample) → Bundle (q263 (q265.run (q271.run i))).C (q266 (q271.run i))) (q273 : Rep q271.stage y q272) => have q274 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q263 (q265.run
        (q271.run i))) (@Transfer.Prog.models_empty q271.stage) (Rep.reidx (Rep.reidx q264 q265) q271) :); have q275 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ b.val _ (fun i => q266 (q271.run i)) q274
        (@Rep.reidx _ q10 _ b.val q266 q267 q271) :); have q276 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) q47 _ y _ q272 q275 q273 :); have q277 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ q103.val _
        (fun i => fog (q263 (q265.run (q271.run i))) (q272 i)) q275 (@Transfer.Prog.rep_read _ _ _ _ _ q10 (Transfer.doneClose _ _ q148) _ q276) :); have q278 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q277 :);
        have q279 := (@Transfer.Prog.fits q271.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ => ρ.1.2.Sig →ₗ[Grid.𝕜 ρ.1.1.2.g] (fog ρ.1.1.2 ρ.2).Sig) (fun ρ => (packIso ρ.1.1.2 ρ.2).toLinearMap)
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) q47 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) b.val) y) (Input.Map z b q103) (fun i => ⟨⟨⟨PUnit.unit, q263 (q265.run (q271.run i))⟩, q266 (q271.run i)⟩, q272 i⟩) q276 q278 :); (Transfer.doneBase q271.stage _ q279 :) :);
        (Transfer.discharge _ _ q47 _ _ q270 q280 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q262 _ _ _ _ (@Transfer.Prog.models_push q262 (PUnit.{1}) _ q4 _ z.f _ q263
        (@Transfer.Prog.models_empty q262) q264)) q281 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q262 (Type 2) Frame) q283 :)
      have q316 := fun (q1 : ShelfModel.Stage) => have q314 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q312 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q310 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q7.run i))).g) (q9 : Rep q7.stage a.val q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run
        (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q11 :); have q309 := (fun (q13 : Reidx q7.stage)
        (q14 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q7.run (q13.run i)))).g) (q15 : Rep q13.stage b.val q14) => have q307 := (fun (q16 : Reidx q13.stage) (q17 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q7.run (q13.run
        (q16.run i))))).g) (q18 : Rep q16.stage c.val q17) => have q19 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q13) q16 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run
        (q13.run (q16.run i))))) (@Transfer.Prog.models_empty q16.stage) q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.roll.Ω) _ _ q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ (Input.Ω z) _
        (fun i => (q2 (q5.run (q7.run (q13.run (q16.run i))))).roll.Ω) (@Transfer.Prog.models_empty q16.stage) q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q13.run (q16.run i))) q20
        (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val q8 q9 q13) q16) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ b.val _ (fun i => q14 (q16.run i)) q24 (Rep.reidx q15 q16) :);
        have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ ((Input.pair z a b).val) _ (fun i => Shape.prod (q8 (q13.run
        (q16.run i))) (q14 (q16.run i))) q20 q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ c.val _ q17 q27 q18 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q28 :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ q30 _ (fun i => Shape.Hom (Shape.prod (q8 (q13.run (q16.run i))) (q14 (q16.run i))) (q17 i)) q23 q29 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q31 :); have q306 := (fun (q33 : Reidx q16.stage) (q34 : (i : ShelfModel.Sample) → (q2 (q5.run (q7.run (q13.run (q16.run (q33.run i)))))).roll.Ω → Shape.Hom (Shape.prod (q8 (q13.run (q16.run (q33.run i)))) (q14
        (q16.run (q33.run i)))) (q17 (q33.run i))) (q35 : Rep q33.stage test q34) => have q304 := (fun (q37 : Reidx q33.stage) (q38 : (i : ShelfModel.Sample) → (q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run i))))))).roll.Ω)
        (q39 : Rep q37.stage i q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run i))))))) (@Transfer.Prog.models_empty q37.stage)
        (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q19 q33) q37) :); have q41 := (Rep.reidx (@Rep.reidx _ q10 _ b.val _ (Rep.reidx q15 q16) q33) q37 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ b.val _
        (fun i => q14 (q16.run (q33.run (q37.run i)))) q40 q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q42 :); have q50 := (Rep.reidx (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val _
        (@Rep.reidx _ q10 _ a.val q8 q9 q13) q16) q33) q37 :); have q303 := (fun (q44 : Reidx q37.stage) (q45 : (i : ShelfModel.Sample) → Bundle (q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))).C (q14 (q16.run
        (q33.run (q37.run (q44.run i)))))) (q46 : Rep q44.stage y q45) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run (q44.run i))))))))
        (@Transfer.Prog.models_empty q44.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q19 q33) q37) q44) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8
        (q13.run (q16.run (q33.run (q37.run (q44.run i)))))) q49 (Rep.reidx q50 q44) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ b.val _ (fun i => q14 (q16.run (q33.run (q37.run (q44.run i))))) q51
        (@Rep.reidx _ q10 _ b.val _ q41 q44) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _
        ((Input.pair z a b).val) _ (fun i => Shape.prod (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i)))))) (q14 (q16.run (q33.run (q37.run (q44.run i)))))) q49 q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.2.g) q10 _ c.val _ (fun i => q17 (q33.run (q37.run (q44.run i)))) q54 (@Rep.reidx _ q10 _ c.val _ (@Rep.reidx _ q10 _ c.val _ (@Rep.reidx _ q10 _ c.val q17 q18 q33) q37) q44) :); have q71 := (Transfer.Prog.models_push _
        (fun ρ => Shape ρ.2.g) q10 _ c.val _ (fun i => q17 (q33.run (q37.run (q44.run i)))) q49 (@Rep.reidx _ q10 _ c.val _ (@Rep.reidx _ q10 _ c.val _ (@Rep.reidx _ q10 _ c.val q17 q18 q33) q37) q44) :);
        have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q70) _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q10 _ ((codeReg c).val) _ (fun i => Shape.Code.shape (Shape.code (q17 (q33.run
        (q37.run (q44.run i)))))) q55 q72 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q90) _ q71 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map z c (codeReg c)) _
        (encode c) _ (fun i => (Shape.codeIso (q17 (q33.run (q37.run (q44.run i))))).toLinearMap) q73 q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ (Input.Ω z) _ (fun i => (q2 (q5.run (q7.run (q13.run (q16.run
        (q33.run (q37.run (q44.run i)))))))).roll.Ω) (@Transfer.Prog.models_empty q44.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q49) :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q55 :);
        have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ q30 _ (fun i => Shape.Hom (Shape.prod (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i)))))) (q14 (q16.run (q33.run (q37.run (q44.run i)))))) (q17 (q33.run (q37.run
        (q44.run i))))) q93 q94 :); have q96 := (Rep.reidx (@Rep.reidx _ q36 _ test q34 q35 q37) q44 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q36 _ test _ (fun i => q34 (q37.run (q44.run i))) q95 q96 :);
        have q98 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Input.Ω z) _ i _ (fun i => q38 (q44.run i)) q97 (@Rep.reidx _ _ _ i q38 q39 q44) :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1
        (Input.Ω z) q30 test i) _ q98 :); have q100 := (@Transfer.Prog.models_push q44.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ =>
        Shape.Hom ρ.1.1.1.2 ρ.1.1.2) q30 (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map z c (codeReg c)) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q10 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q10 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (Input.pair z a b).val) c.val) (codeReg c).val) (encode c)) (ieval test i) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2
        (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))⟩, Shape.prod (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i)))))) (q14 (q16.run (q33.run (q37.run (q44.run i)))))⟩, q17 (q33.run (q37.run
        (q44.run i)))⟩, Shape.Code.shape (Shape.code (q17 (q33.run (q37.run (q44.run i)))))⟩, (Shape.codeIso (q17 (q33.run (q37.run (q44.run i))))).toLinearMap⟩) (fun i => q34 (q37.run (q44.run i)) (q38 (q44.run i))) q92 q99 :);
        have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q123) _ (@Transfer.Prog.models_push _ _ _ q10 _ a.val _ _ q49 (Rep.reidx q50 q44)) :); have q125 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.2.g) q10 _ q102.val _ (fun i => Shape.Code.shape (Shape.code (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))) q49 q124 :); have q149 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q148) _
        (@Transfer.Prog.models_push _ _ _ q47 _ y _ q45 (@Transfer.Prog.models_push _ _ _ q10 _ b.val _ _ q49 (@Rep.reidx _ q10 _ b.val _ q41 q44)) q46) :); have q150 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ q103.val _
        (fun i => fog (q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))) (q45 i)) q125 q149 :); have q151 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z q102.val q103.val) _ q150 :);
        have q152 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ q101.val _ (fun i => Shape.prod (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i)))))) (q14 (q16.run (q33.run (q37.run (q44.run i)))))) q49 q53 :);
        have q153 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ q104.val _ (fun i => Shape.prod (Shape.Code.shape (Shape.code (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))) (fog (q2 (q5.run (q7.run (q13.run
        (q16.run (q33.run (q37.run (q44.run i)))))))) (q45 i))) q152 q151 :); have q154 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q10 _ ((codeReg c).val) _ (fun i => Shape.Code.shape (Shape.code (q17 (q33.run (q37.run
        (q44.run i)))))) q153 q72 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ q105 _ (fun i => Shape.Hom (Shape.prod (Shape.Code.shape (Shape.code (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))) (fog (q2
        (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))) (q45 i))) (Shape.Code.shape (Shape.code (q17 (q33.run (q37.run (q44.run i))))))) q93 (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q10 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q10 _ _ _ _ q49 q151) q72)) :); have q222 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q13.run (q16.run (q33.run
        (q37.run (q44.run i)))))) q49 (Rep.reidx q50 q44) :); have q223 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ b.val _ (fun i => q14 (q16.run (q33.run (q37.run (q44.run i))))) q222 (Rep.reidx q41 q44) :);
        have q224 := (Rep.reidx (@Rep.reidx _ q10 _ c.val _ (@Rep.reidx _ q10 _ c.val q17 q18 q33) q37) q44 :); have q225 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q10 _ c.val _ (fun i => q17 (q33.run (q37.run
        (q44.run i)))) q223 q224 :); have q226 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) q47 _ y _ q45 q225 q46 :); have q227 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2.roll.Ω → Shape.Hom
        (Shape.prod ρ.1.1.1.2 ρ.1.1.2) ρ.1.2) q36 _ test _ (fun i => q34 (q37.run (q44.run i))) q226 q96 :); have q228 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q221) _ q227 :); have q229 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) q210 _ q106 _ (fun i => packed (q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))) (q45 i) (q34 (q37.run (q44.run i)))) q155 q228 :); have q230 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) (Input.Ω z) _ i _ (fun i => q38 (q44.run i)) q229 (@Rep.reidx _ _ _ i q38 q39 q44) :); have q231 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Input.Ω z) q105 q106 i) _ q230 :);
        have q232 := (@Transfer.Prog.models_push q44.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q105 (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q10 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q10 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q101.val) q104.val) (codeReg c).val) (ieval q106 i) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run
        (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))⟩, Shape.prod (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i)))))) (q14 (q16.run (q33.run (q37.run (q44.run i)))))⟩, Shape.prod (Shape.Code.shape (Shape.code (q8 (q13.run
        (q16.run (q33.run (q37.run (q44.run i)))))))) (fog (q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))) (q45 i))⟩, Shape.Code.shape (Shape.code (q17 (q33.run (q37.run (q44.run i)))))⟩) (fun i => packed (q2
        (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))) (q45 i) (q34 (q37.run (q44.run i))) (q38 (q44.run i))) q154 q231 :); have q252 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q251) _ q222 :);
        have q253 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ a.val _ (fun i => q8 (q13.run (q16.run (q33.run (q37.run (q44.run i)))))) q152 (Rep.reidx q50 q44) :); have q254 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.1.2.g) q10 _ q102.val _ (fun i => Shape.Code.shape (Shape.code (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))) q253 q124 :); have q255 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.2 ρ.2)
        (Input.Map z a q102) _ (encode a) _ (fun i => (Shape.codeIso (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i))))))).toLinearMap) q254 q252 :); have q256 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_6 z a b) _ q223 :);
        have q257 := (@Transfer.Prog.models_push q44.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map z q101 a)
        (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map z a q102) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q10 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q10 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q101.val) a.val) q102.val) (encode a)) (@Knobs.fst (Input.knobs z) a b) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2
        (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))⟩, Shape.prod (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i)))))) (q14 (q16.run (q33.run (q37.run (q44.run i)))))⟩, q8 (q13.run (q16.run (q33.run (q37.run
        (q44.run i)))))⟩, Shape.Code.shape (Shape.code (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))⟩, (Shape.codeIso (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i))))))).toLinearMap⟩) (fun i => LinearMap.fst (Grid.𝕜 (q2
        (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))).g) (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i)))))).Sig (q14 (q16.run (q33.run (q37.run (q44.run i))))).Sig) q255 q256 :);
        have q258 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ q102.val _ (fun i => Shape.Code.shape (Shape.code (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))) q152 q124 :);
        have q259 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q10 _ q103.val _ (fun i => fog (q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))) (q45 i)) q258 q149 :);
        have q260 := (@Transfer.Prog.models_push q44.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (Input.Map z q101 q102) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q10 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q10 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q101.val) q102.val) q103.val) (@Knobs.Arr.comp (Input.knobs z) q101 a q102 (encode a) (@Knobs.fst
        (Input.knobs z) a b)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))⟩, Shape.prod (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i)))))) (q14 (q16.run (q33.run (q37.run
        (q44.run i)))))⟩, Shape.Code.shape (Shape.code (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))⟩, fog (q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))) (q45 i)⟩) (fun i => (Shape.codeIso (q8
        (q13.run (q16.run (q33.run (q37.run (q44.run i))))))).toLinearMap ∘ₗ LinearMap.fst (Grid.𝕜 (q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))).g) (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i)))))).Sig
        (q14 (q16.run (q33.run (q37.run (q44.run i))))).Sig) q259 (Transfer.Prog.rep_read _ _ _ _ _ q234 _ q257) :); have q286 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q285) _
        (@Transfer.Prog.models_push _ _ _ q47 _ y _ q45 (@Transfer.Prog.models_push _ _ _ q10 _ b.val _ _ q49 (Rep.reidx q41 q44)) q46) :); have q287 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ b.val _ (fun i => q14
        (q16.run (q33.run (q37.run (q44.run i))))) q152 (Rep.reidx q41 q44) :); have q288 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q10 _ q103.val _ (fun i => fog (q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run
        (q44.run i)))))))) (q45 i)) q287 q149 :); have q289 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map z b q103) _ (fogEncode y) _ (fun i => (packIso (q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run
        (q44.run i)))))))) (q45 i)).toLinearMap) q288 q286 :); have q290 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_7 z a b) _ q223 :); have q291 := (@Transfer.Prog.models_push q44.stage
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map z q101 b) (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map z b q103) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g)
        (fun ρ => Shape ρ.1.1.2.g) q10 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q101.val) b.val) q103.val) (fogEncode y)) (@Knobs.snd (Input.knobs z) a b) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run
        (q44.run i)))))))⟩, Shape.prod (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i)))))) (q14 (q16.run (q33.run (q37.run (q44.run i)))))⟩, q14 (q16.run (q33.run (q37.run (q44.run i))))⟩, fog (q2 (q5.run (q7.run (q13.run (q16.run
        (q33.run (q37.run (q44.run i)))))))) (q45 i)⟩, (packIso (q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))) (q45 i)).toLinearMap⟩) (fun i => LinearMap.snd (Grid.𝕜 (q2 (q5.run (q7.run (q13.run (q16.run (q33.run
        (q37.run (q44.run i)))))))).g) (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i)))))).Sig (q14 (q16.run (q33.run (q37.run (q44.run i))))).Sig) q289 q290 :); have q292 := (@Transfer.Prog.models_push q44.stage
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.1.2 ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.2) (Input.Map z q101 q103) (@Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (Input.Map z q101 q102) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q10 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q10 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q101.val) q102.val) q103.val) (@Knobs.Arr.comp (Input.knobs z) q101 a q102 (encode a) (@Knobs.fst
        (Input.knobs z) a b))) (@Knobs.Arr.comp (Input.knobs z) q101 b q103 (fogEncode y) (@Knobs.snd (Input.knobs z) a b)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))⟩, Shape.prod (q8
        (q13.run (q16.run (q33.run (q37.run (q44.run i)))))) (q14 (q16.run (q33.run (q37.run (q44.run i)))))⟩, Shape.Code.shape (Shape.code (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))⟩, fog (q2 (q5.run (q7.run (q13.run
        (q16.run (q33.run (q37.run (q44.run i)))))))) (q45 i)⟩, (Shape.codeIso (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i))))))).toLinearMap ∘ₗ LinearMap.fst (Grid.𝕜 (q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run
        (q44.run i)))))))).g) (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i)))))).Sig (q14 (q16.run (q33.run (q37.run (q44.run i))))).Sig⟩) (fun i => (packIso (q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run (q44.run i))))))))
        (q45 i)).toLinearMap ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))).g) (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i)))))).Sig (q14 (q16.run (q33.run (q37.run
        (q44.run i))))).Sig) q260 (Transfer.Prog.rep_read _ _ _ _ _ q261 _ q291) :); have q293 := (@Transfer.Prog.models_push q44.stage
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map z q101 q104) (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q105 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ =>
        Shape ρ.1.1.2.g) q10 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) q101.val) q104.val) (codeReg c).val) (ieval q106 i)) q107 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))⟩, Shape.prod (q8 (q13.run (q16.run
        (q33.run (q37.run (q44.run i)))))) (q14 (q16.run (q33.run (q37.run (q44.run i)))))⟩, Shape.prod (Shape.Code.shape (Shape.code (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))) (fog (q2 (q5.run (q7.run (q13.run (q16.run
        (q33.run (q37.run (q44.run i)))))))) (q45 i))⟩, Shape.Code.shape (Shape.code (q17 (q33.run (q37.run (q44.run i)))))⟩, packed (q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))) (q45 i) (q34 (q37.run
        (q44.run i))) (q38 (q44.run i))⟩) (fun i => LinearMap.prod ((Shape.codeIso (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i))))))).toLinearMap ∘ₗ LinearMap.fst (Grid.𝕜 (q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run
        (q44.run i)))))))).g) (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i)))))).Sig (q14 (q16.run (q33.run (q37.run (q44.run i))))).Sig) ((packIso (q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run (q44.run i))))))))
        (q45 i)).toLinearMap ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))).g) (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i)))))).Sig (q14 (q16.run (q33.run (q37.run
        (q44.run i))))).Sig)) q232 (Transfer.Prog.rep_read _ _ _ _ _ q233 _ q292) :); have q294 := (Transfer.Prog.rep_read _ _ _ _ _ q48 _ q100 :); have q295 := (Transfer.Prog.rep_read _ _ _ _ _ q108 _ q293 :); have q296 := (@Transfer.tr_eq
        (q44.stage : ShelfModel.Stage) ((Input.Map z (Input.pair z a b) (codeReg c)) : Obj) ((fun i => Shape.Hom (Shape.prod (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i)))))) (q14 (q16.run (q33.run (q37.run (q44.run i))))))
        (Shape.Code.shape (Shape.code (q17 (q33.run (q37.run (q44.run i))))))) : (ShelfModel.Sample → Type)) ((Knobs.Arr.comp (encode c) (ieval test i)) : ((Input.knobs z).Arr (Input.pair z a b) (codeReg c))) ((Knobs.Arr.comp
        (ieval q106 i) q107) : ((Input.knobs z).Arr q101 (codeReg c))) ((fun i => (Shape.codeIso (q17 (q33.run (q37.run (q44.run i))))).toLinearMap ∘ₗ q34 (q37.run (q44.run i)) (q38 (q44.run i))) : ((i : ShelfModel.Sample) → (Shape.prod (q8
        (q13.run (q16.run (q33.run (q37.run (q44.run i)))))) (q14 (q16.run (q33.run (q37.run (q44.run i)))))).Sig →ₗ[Grid.𝕜 (q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))).g] (Shape.Code.shape (Shape.code (q17
        (q33.run (q37.run (q44.run i)))))).Sig)) ((fun i => packed (q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))) (q45 i) (q34 (q37.run (q44.run i))) (q38 (q44.run i)) ∘ₗ LinearMap.prod ((Shape.codeIso (q8
        (q13.run (q16.run (q33.run (q37.run (q44.run i))))))).toLinearMap ∘ₗ LinearMap.fst (Grid.𝕜 (q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))).g) (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i)))))).Sig
        (q14 (q16.run (q33.run (q37.run (q44.run i))))).Sig) ((packIso (q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))) (q45 i)).toLinearMap ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q5.run (q7.run (q13.run (q16.run (q33.run
        (q37.run (q44.run i)))))))).g) (q8 (q13.run (q16.run (q33.run (q37.run (q44.run i)))))).Sig (q14 (q16.run (q33.run (q37.run (q44.run i))))).Sig)) : ((i : ShelfModel.Sample) → (Shape.prod (q8 (q13.run (q16.run (q33.run (q37.run
        (q44.run i)))))) (q14 (q16.run (q33.run (q37.run (q44.run i)))))).Sig →ₗ[Grid.𝕜 (q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run (q44.run i)))))))).g] (Shape.Code.shape (Shape.code (q17 (q33.run (q37.run
        (q44.run i)))))).Sig)) q294 q295 :); have q301 : (∀ (q297 : ShelfModel.Sample), (Shape.codeIso (q17 (q33.run (q37.run (q44.run q297))))).toLinearMap ∘ₗ q34 (q37.run (q44.run q297)) (q38 (q44.run q297)) = packed (q2 (q5.run (q7.run
                                               (q13.run (q16.run (q33.run (q37.run (q44.run q297)))))))) (q45 q297) (q34 (q37.run (q44.run q297))) (q38 (q44.run q297)) ∘ₗ LinearMap.prod ((Shape.codeIso (q8 (q13.run (q16.run (q33.run
                                               (q37.run (q44.run q297))))))).toLinearMap ∘ₗ LinearMap.fst (Grid.𝕜 (q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run (q44.run q297)))))))).g) (q8 (q13.run (q16.run (q33.run (q37.run
                                               (q44.run q297)))))).Sig (q14 (q16.run (q33.run (q37.run (q44.run q297))))).Sig) ((packIso (q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run (q44.run q297))))))))
                                               (q45 q297)).toLinearMap ∘ₗ LinearMap.snd (Grid.𝕜 (q2 (q5.run (q7.run (q13.run (q16.run (q33.run (q37.run (q44.run q297)))))))).g) (q8 (q13.run (q16.run (q33.run (q37.run (q44.run q297)))))).Sig
                                               (q14 (q16.run (q33.run (q37.run (q44.run q297))))).Sig)) := (fun (q297 : ShelfModel.Sample) => let q298 := (q33.run (q37.run (q44.run q297)) :); let q299 := (q13.run (q16.run q298) :); (q0 (q2
        (q5.run (q7.run q299))) (q8 q299) (q14 (q16.run q298)) (q17 q298) (q34 (q37.run (q44.run q297))) (q38 (q44.run q297)) (q45 q297) :) :); (Transfer.doneBase q44.stage _ (Transfer.finish _ _ q296 q301) :) :);
        (Transfer.discharge _ _ q47 _ _ q43 q303 :) :); (Transfer.discharge _ _ (Input.Ω z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ q4 _ z.f _ q19 q33))) q304 :) :); (Transfer.discharge _ _ q36 _ _ q32 q306 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx q3 q5) q7) q13))) q307 :) :); (Transfer.discharge _ _ q10 _ _ q12 q309 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q310 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q312 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q314 :)
      exact Transfer.doneClose _ _ q316); clear y test natural i; intro F capture capture capture test i y)
  apply LinearMap.ext
  rintro ⟨x,y⟩
  simp [packed]

/-- Internal quote via `bid`. -/
def tender : ℝˢ := Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Bundle
  (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% (delta% ρ.1).2)) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).roll.Ω → Shape.Hom (Shape.prod (delta% (delta% (delta% (delta% ρ.1).1).1).2)
  (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2))) (fun ρ => ℝ) (fun ρ => bid (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Bundle (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% (delta% ρ.1).2))
  (fun ρ => (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).roll.Ω → Shape.Hom (Shape.prod (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2)) (Arr (Input.Ω z) (Input.Map z
  (Input.pair z a b) c)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) (fun ρ => Bundle
  (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% (delta% ρ.1).2)) (Input.Ore z b) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Shape
  (delta% (delta% (delta% ρ.1).1).2).g) (Input.shapes z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (Input.shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
  (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) (delta% b.1)) (delta% c.1)) y) test) (fixed ℝ) (by
                       (set_option backward.isDefEq.respectTransparency false in
                        let q7 := Input.shapes z
                        let q32 := Input.Map z (Input.pair z a b) c
                        have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q52 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
                          (q6 : Rep q4.stage b.val q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                          have q9 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q9 :); have q50 := (fun (q11 : Reidx q4.stage)
                          (q12 : (i : ShelfModel.Sample) → Bundle (q2 (q4.run (q11.run i))).C (q5 (q11.run i))) (q13 : Rep q11.stage y q12) => have q48 := (fun (q14 : Reidx q11.stage) (q15 : (i : ShelfModel.Sample) → Shape (q2 (q4.run
                          (q11.run (q14.run i)))).g) (q16 : Rep q14.stage a.val q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run (q14.run i))))
                          (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q17 :); have q47 := (fun (q19 : Reidx q14.stage)
                          (q20 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q11.run (q14.run (q19.run i))))).g) (q21 : Rep q19.stage c.val q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                          (Input.Ω z) _ (fun i => (q2 (q4.run (q11.run (q14.run (q19.run i))))).roll.Ω) (@Transfer.Prog.models_empty q19.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
                          (@Transfer.Prog.models_empty q19.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q19))) :); have q23 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q19 :);
                          have q24 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run (q14.run (q19.run i))))) (@Transfer.Prog.models_empty q19.stage) q23 :);
                          have q25 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q15 (q19.run i)) q24 (Rep.reidx q16 q19) :); have q26 := (Rep.reidx (@Rep.reidx _ q7 _ b.val _
                          (@Rep.reidx _ q7 _ b.val q5 q6 q11) q14) q19 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q5 (q11.run (q14.run (q19.run i)))) q25 q26 :);
                          have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ ((Input.pair z a b).val) _ (fun i => Shape.prod
                          (q15 (q19.run i)) (q5 (q11.run (q14.run (q19.run i))))) q24 q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ c.val _ q20 q29 q21 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ =>
                          Shape.Hom ρ.1.2 ρ.2) _ _ q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q32 _ (fun i => Shape.Hom (Shape.prod (q15 (q19.run i)) (q5 (q11.run (q14.run (q19.run i)))))
                          (q20 i)) q22 q31 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q45 := (fun (q35 : Reidx q19.stage) (q36 : (i : ShelfModel.Sample) → (q2 (q4.run (q11.run (q14.run (q19.run
                          (q35.run i)))))).roll.Ω → Shape.Hom (Shape.prod (q15 (q19.run (q35.run i))) (q5 (q11.run (q14.run (q19.run (q35.run i)))))) (q20 (q35.run i))) (q37 : Rep q35.stage test q36) =>
                          have q38 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run (q14.run (q19.run (q35.run i)))))) (@Transfer.Prog.models_empty q35.stage)
                          (@Rep.reidx _ _ _ z.f _ q23 q35) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q15 (q19.run (q35.run i))) q38 (Rep.reidx (Rep.reidx q16 q19) q35) :);
                          have q40 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q5 (q11.run (q14.run (q19.run (q35.run i))))) q39 (Rep.reidx q26 q35) :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
                          Shape ρ.1.1.2.g) q7 _ c.val _ (fun i => q20 (q35.run i)) q40 (@Rep.reidx _ q7 _ c.val q20 q21 q35) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) (Input.Ore z b) _ y _ (fun i =>
                          q12 (q14.run (q19.run (q35.run i)))) q41 (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y q12 q13 q14) q19) q35) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2.roll.Ω → Shape.Hom
                          (Shape.prod ρ.1.1.1.2 ρ.1.1.2) ρ.1.2) (Arr (Input.Ω z) q32) _ test _ q36 q42 q37 :); have q44 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => bid ρ.1.1.1.1.1.2 ρ.1.2 ρ.2) _ (fixed ℝ) _ q43
                          (@Transfer.tr_std q35.stage Type ℝ) :); (Transfer.doneBase q35.stage _ q44 :) :); (Transfer.discharge _ _ (Arr (Input.Ω z) q32) _ _ q34 q45 :) :); (Transfer.discharge _ _ q7 _ _ q18 q47 :) :);
                          (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _
                          (Rep.reidx q3 q4) q11))) q48 :) :); (Transfer.discharge _ _ (Input.Ore z b) _ _ q10 q50 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                          (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q54 :)
                        exact Transfer.doneClose _ _ q56))

theorem legal_tender : Legal (@tender z) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => Transfer.Prog.plot_read
                                                 ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Bundle ρ.1.1.1.2.C ρ.1.2) × (ρ.1.1.1.1.2.roll.Ω → Shape.Hom
                                                 (Shape.prod ρ.1.1.1.2 ρ.1.1.2) ρ.1.2)) (fun ρ => ℝ) (fun ρ => bid ρ.1.1.1.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push
  ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Bundle ρ.1.1.1.2.C ρ.1.2) (fun ρ => ρ.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod ρ.1.1.1.2 ρ.1.1.2) ρ.1.2) (Transfer.Prog.plot_push
  ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ =>
  Shape ρ.1.1.2.g) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ =>
  Frame) (fixed Frame) Transfer.Prog.empty z.2) J_4) (plot_val (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4)))))))) (plot_val (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))
  (plot_val (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4)))) ‹Plot x_4›)

def Eligible (r : Pool z) := Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (delta% (delta% ρ.1).2).C (delta% ρ.2)) × ((delta% (delta% (delta% ρ.1).1).2).C.Key → Prop)) (fun ρ =>
  ∀ (i : (delta% (delta% ρ.1).2).l.I), (delta% ρ.2) ((delta% (delta% ρ.1).2).l.slot i)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (delta% (delta% ρ.1).2).C (delta% ρ.2)) (fun ρ =>
  (delta% (delta% (delta% ρ.1).1).2).C.Key → Prop) (Book z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle (delta% (delta% ρ.1).2).C (delta% ρ.2)) (Input.Ore z b) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% b.1)) y) (delta% r.1))

set_option maxHeartbeats 4000000 in
theorem hposted_tender (r : Pool z) (hy : z.Fine y) (he : Eligible y r) :
    hposted (packet y) (hpacked y test) (tender y test) := by
  have va : z.sz a ≤ z.Gbig := by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 := Input.Gbig z
                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                   let q5 := Tropic.Step.one q4
                                   have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.G) q2 q5) (@Iff.refl _) (And.left (@And.right _ _ (@Input.g_size z)))
                                   have q9 := fun (q7 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                                   let q11 := Tropic.Op.sub q4 (Input.sz z a) q2
                                   let q12 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => Input.sz z a) fun h => q11) }
                                   have q13 := Tropic.spot_intro q4 q12 2 (Input.sz z a) 7 rfl rfl
                                   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 3 q11 7 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q2 7 rfl rfl) _ _ q13 (Tropic.Op.subRow q4 (Input.sz z a) q2)
                                   have q15 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                   have q23 := fun (q21 : Tropic.Good q4 true true q2) => have q22 := (Tropic.Step.sign_zero q4 q2 (@And.left _ _ (@Input.g_size z)) q21 :); (Tropic.Step.cmp_z _ _ _ _ q6 q22 :)
                                   have q29 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                   have q31 := fun (q1 : ¬Input.sz z a ≤ q2) => have q18 := (fun (q16 : ¬Tropic.Good q4 true false q11) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q2) (@Tropic.Step.sign_cover q4 q11 q16)) :);
                                     have q19 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q4 q12 3 q11 7 rfl rfl) (Classical.byContradiction q18) :); have q25 := (fun (q10 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q2
                                     (Input.sz z a)) => have q20 := (Tropic.Lin.plus q4 q12 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q13 q10) (Tropic.Pack.spot
                                     (Nat.pow 7 3)) q19 :); (Tropic.Lin.finish q4 q12 true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q20) 0 (@Tropic.checked q4 q12 _ 7 rfl rfl) q23 :) :); have q26 := (Tropic.Step.cmp_link _ _ _ _
                                     (Classical.byContradiction q25) (Tropic.Step.cmp_z _ _ _ _ q6) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ (Tropic.spot_intro q4 q12 0 q5 7 rfl rfl) (And.right (Input.sz_mod z a)) q26
                                     (Tropic.Mag.rootMark q4 (Scale.v z.G)) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 1 q2 7 rfl rfl) _ _ q13 (Classical.byContradiction q25) (Tropic.Step.cmp_z _ _ _ _ q6)
                                     (Tropic.Mag.twoMark q4 (Scale.v z.G)) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 0 q5 7 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q2 7 rfl rfl) q6 q9 _
                                     (Tropic.Mag.plus _ _ _ _ q27 _ q28) q29 :); (Tropic.Mag.finish _ _ q30 :)
                                   exact Classical.byContradiction q31)
  have vb : z.sz b ≤ z.Gbig := by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 := Input.Gbig z
                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                   let q5 := Tropic.Step.one q4
                                   have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.G) q2 q5) (@Iff.refl _) (And.left (@And.right _ _ (@Input.g_size z)))
                                   have q9 := fun (q7 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                                   let q11 := Tropic.Op.sub q4 (Input.sz z b) q2
                                   let q12 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => Input.sz z b) fun h => q11) }
                                   have q13 := Tropic.spot_intro q4 q12 2 (Input.sz z b) 7 rfl rfl
                                   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 3 q11 7 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q2 7 rfl rfl) _ _ q13 (Tropic.Op.subRow q4 (Input.sz z b) q2)
                                   have q15 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                   have q23 := fun (q21 : Tropic.Good q4 true true q2) => have q22 := (Tropic.Step.sign_zero q4 q2 (@And.left _ _ (@Input.g_size z)) q21 :); (Tropic.Step.cmp_z _ _ _ _ q6 q22 :)
                                   have q29 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                   have q31 := fun (q1 : ¬Input.sz z b ≤ q2) => have q18 := (fun (q16 : ¬Tropic.Good q4 true false q11) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q2) (@Tropic.Step.sign_cover q4 q11 q16)) :);
                                     have q19 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q4 q12 3 q11 7 rfl rfl) (Classical.byContradiction q18) :); have q25 := (fun (q10 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q2
                                     (Input.sz z b)) => have q20 := (Tropic.Lin.plus q4 q12 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q13 q10) (Tropic.Pack.spot
                                     (Nat.pow 7 3)) q19 :); (Tropic.Lin.finish q4 q12 true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q20) 0 (@Tropic.checked q4 q12 _ 7 rfl rfl) q23 :) :); have q26 := (Tropic.Step.cmp_link _ _ _ _
                                     (Classical.byContradiction q25) (Tropic.Step.cmp_z _ _ _ _ q6) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ (Tropic.spot_intro q4 q12 0 q5 7 rfl rfl) (And.right (Input.sz_mod z b)) q26
                                     (Tropic.Mag.rootMark q4 (Scale.v z.G)) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 1 q2 7 rfl rfl) _ _ q13 (Classical.byContradiction q25) (Tropic.Step.cmp_z _ _ _ _ q6)
                                     (Tropic.Mag.twoMark q4 (Scale.v z.G)) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 0 q5 7 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q2 7 rfl rfl) q6 q9 _
                                     (Tropic.Mag.plus _ _ _ _ q27 _ q28) q29 :); (Tropic.Mag.finish _ _ q30 :)
                                   exact Classical.byContradiction q31)
  have vc : z.sz c ≤ z.Gbig := by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 := Input.Gbig z
                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                   let q5 := Tropic.Step.one q4
                                   have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.G) q2 q5) (@Iff.refl _) (And.left (@And.right _ _ (@Input.g_size z)))
                                   have q9 := fun (q7 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                                   let q11 := Tropic.Op.sub q4 (Input.sz z c) q2
                                   let q12 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => Input.sz z c) fun h => q11) }
                                   have q13 := Tropic.spot_intro q4 q12 2 (Input.sz z c) 7 rfl rfl
                                   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 3 q11 7 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q2 7 rfl rfl) _ _ q13 (Tropic.Op.subRow q4 (Input.sz z c) q2)
                                   have q15 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                   have q23 := fun (q21 : Tropic.Good q4 true true q2) => have q22 := (Tropic.Step.sign_zero q4 q2 (@And.left _ _ (@Input.g_size z)) q21 :); (Tropic.Step.cmp_z _ _ _ _ q6 q22 :)
                                   have q29 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                   have q31 := fun (q1 : ¬Input.sz z c ≤ q2) => have q18 := (fun (q16 : ¬Tropic.Good q4 true false q11) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q2) (@Tropic.Step.sign_cover q4 q11 q16)) :);
                                     have q19 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q4 q12 3 q11 7 rfl rfl) (Classical.byContradiction q18) :); have q25 := (fun (q10 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q2
                                     (Input.sz z c)) => have q20 := (Tropic.Lin.plus q4 q12 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q13 q10) (Tropic.Pack.spot
                                     (Nat.pow 7 3)) q19 :); (Tropic.Lin.finish q4 q12 true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q20) 0 (@Tropic.checked q4 q12 _ 7 rfl rfl) q23 :) :); have q26 := (Tropic.Step.cmp_link _ _ _ _
                                     (Classical.byContradiction q25) (Tropic.Step.cmp_z _ _ _ _ q6) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ (Tropic.spot_intro q4 q12 0 q5 7 rfl rfl) (And.right (Input.sz_mod z c)) q26
                                     (Tropic.Mag.rootMark q4 (Scale.v z.G)) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 1 q2 7 rfl rfl) _ _ q13 (Classical.byContradiction q25) (Tropic.Step.cmp_z _ _ _ _ q6)
                                     (Tropic.Mag.twoMark q4 (Scale.v z.G)) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 0 q5 7 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q2 7 rfl rfl) q6 q9 _
                                     (Tropic.Mag.plus _ _ _ _ q27 _ q28) q29 :); (Tropic.Mag.finish _ _ q30 :)
                                   exact Classical.byContradiction q31)
  have hs : z.countOre y ≤ z.Gbig := by (set_option backward.isDefEq.respectTransparency false in
                                         let q2 := Input.countOre z y
                                         let q3 := Input.Gbig z
                                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                         let q6 := Tropic.Step.one q5
                                         have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.G) q3 q6) (@Iff.refl _) (And.left (@And.right _ _ (@Input.g_size z)))
                                         have q10 := fun (q8 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
                                         let q12 := Tropic.Op.sub q5 q2 q3
                                         let q13 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q3) (Tropic.fork q5 2 (fun h => q2) fun h => q12) }
                                         have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 3 q12 7 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q3 7 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q2 7 rfl rfl) (Tropic.Op.subRow q5 q2 q3)
                                         have q15 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                         have q24 := fun (q22 : Tropic.Good q5 true true q3) => have q23 := (Tropic.Step.sign_zero q5 q3 (@And.left _ _ (@Input.g_size z)) q22 :); (Tropic.Step.cmp_z _ _ _ _ q7 q23 :)
                                         have q31 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 7 1)))))) 7 rfl rfl
                                         have q33 := fun (q1 : ¬q2 ≤ q3) => have q19 := (fun (q17 : ¬Tropic.Good q5 true false q12) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q2 q3) (@Tropic.Step.sign_cover q5 q12 q17)) :);
                                           have q20 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q5 q13 3 q12 7 rfl rfl) (Classical.byContradiction q19) :); have q26 := (fun (q11 : ¬Tropic.Promo q5 true q3 q2) =>
                                           have q16 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q13 2 q2 7 rfl rfl) q11 :); have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q16
                                           (Tropic.Pack.spot (Nat.pow 7 3)) q20 :); (Tropic.Lin.finish q5 q13 true q3 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q21) 0 (@Tropic.checked q5 q13 _ 7 rfl rfl) q24 :) :);
                                           have q27 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q26) :); have q28 := (Tropic.Step.cmp_link _ (Tropic.Step.two q5) _ _ q27 (Tropic.Step.cmp_z _ _ _ _ q7) :);
                                           have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 2 q2 7 rfl rfl) _ _ (Tropic.spot_intro q5 q13 0 q6 7 rfl rfl) hy q28 (Tropic.Mag.rootMark q5 (Scale.v z.G)) :);
                                           have q30 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _ (Tropic.spot_intro q5 q13 1 q3 7 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q2 7 rfl rfl) q27 (Tropic.Step.cmp_z _ _ _ _ q7)
                                           (Tropic.Mag.twoMark q5 (Scale.v z.G)) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q3 7 rfl rfl) q7 q10 _
                                           (Tropic.Mag.plus _ _ _ _ q29 _ q30) q31 :); (Tropic.Mag.finish _ _ q32 :)
                                         exact Classical.byContradiction q33)
  have rich := r.rich
  (suffices q0 : ∀ (capture : Frame), ∀ (x16 : Shape capture.g), (Shape.vol x16 ≤ Nat.cast capture.s.G) → ∀ (x18 : Shape capture.g), (Shape.vol x18 ≤ Nat.cast capture.s.G) → ∀ (x20 : Shape capture.g), (Shape.vol x20 ≤ Nat.cast capture.s.G) → ∀ (x22 : Bundle capture.C x18), (@LE.le ℝ _
     (Nat.cast (SlotList.size x22.l)) (Nat.cast capture.s.G)) → ∀ (x24 : capture.C.Key → Prop), (Inv.Palette.Rich capture.extra x24) → (∀ (i : x22.l.I), x24 (x22.l.slot i)) → ∀ (x27 : capture.roll.Ω → Shape.Hom
     (Shape.prod x16 x18) x20), @Posted capture (Shape.Code.shape (Shape.code x16)) (fog capture x22) (Shape.Code.shape (Shape.code x20)) (pack capture x22) (packed capture x22 x27) (bid capture x22 x27) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Frame
      let q8 := Input.shapes z
      let q12 := fixed ℝ
      let q47 := Input.Ore z b
      let q89 := Input.Map z (Input.pair z a b) c
      let q95 := Arr (Input.Ω z) q89
      have q110 := fun (q96 : ShelfModel.Stage) => have q108 := (fun (q97 : ShelfModel.Sample → Frame) (q98 : Rep q96 z.f q97) => have q106 := (fun (q99 : Reidx q96) (q100 : (i : ShelfModel.Sample) → Shape (q97 (q99.run i)).g)
        (q101 : Rep q99.stage a.val q100) => have q102 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q97 (q99.run i)) (@Transfer.Prog.models_empty q99.stage) (Rep.reidx q98 q99) :);
        have q103 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ q100 q102 q101 :); have q104 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q102 :); have q105 := (@Transfer.Prog.fits q99.stage
        ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (fun ρ => Shape.Code.shape (Shape.code ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) a.val) q8 (fun i => ⟨⟨PUnit.unit, q97 (q99.run i)⟩, q100 i⟩) q103 q104 :); (Transfer.doneBase q99.stage _ q105 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q96 _ _ _ _
        (@Transfer.Prog.models_push q96 (PUnit.{1}) _ q4 _ z.f _ q97 (@Transfer.Prog.models_empty q96) q98)) q106 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q96 (Type 2) Frame) q108 :)
      have q136 := fun (q114 : ShelfModel.Stage) => have q134 := (fun (q115 : ShelfModel.Sample → Frame) (q116 : Rep q114 z.f q115) => have q132 := (fun (q117 : Reidx q114) (q118 : (i : ShelfModel.Sample) → Shape (q115 (q117.run i)).g)
        (q119 : Rep q117.stage b.val q118) => have q120 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q115 (q117.run i)) (@Transfer.Prog.models_empty q117.stage) (Rep.reidx q116 q117) :);
        have q121 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ q118 q120 q119 :); have q122 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q121 :); have q131 := (fun (q123 : Reidx q117.stage)
        (q124 : (i : ShelfModel.Sample) → Bundle (q115 (q117.run (q123.run i))).C (q118 (q123.run i))) (q125 : Rep q123.stage y q124) => have q126 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q115 (q117.run
        (q123.run i))) (@Transfer.Prog.models_empty q123.stage) (Rep.reidx (Rep.reidx q116 q117) q123) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ (fun i => q118 (q123.run i)) q126
        (@Rep.reidx _ q8 _ b.val q118 q119 q123) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) q47 _ y _ q124 q127 q125 :); have q129 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q126 :);
        have q130 := (@Transfer.Prog.fits q123.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ => Shape ρ.1.1.2.g) (fun ρ => fog ρ.1.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) q47 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) b.val) y) q8 (fun i => ⟨⟨⟨PUnit.unit, q115 (q117.run (q123.run i))⟩, q118 (q123.run i)⟩, q124 i⟩) q128 q129 :); (Transfer.doneBase q123.stage _ q130 :) :);
        (Transfer.discharge _ _ q47 _ _ q122 q131 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q114 _ _ _ _ (@Transfer.Prog.models_push q114 (PUnit.{1}) _ q4 _ z.f _ q115
        (@Transfer.Prog.models_empty q114) q116)) q132 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q114 (Type 2) Frame) q134 :)
      have q156 := fun (q142 : ShelfModel.Stage) => have q154 := (fun (q143 : ShelfModel.Sample → Frame) (q144 : Rep q142 z.f q143) => have q152 := (fun (q145 : Reidx q142) (q146 : (i : ShelfModel.Sample) → Shape (q143 (q145.run i)).g)
        (q147 : Rep q145.stage c.val q146) => have q148 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q143 (q145.run i)) (@Transfer.Prog.models_empty q145.stage) (Rep.reidx q144 q145) :);
        have q149 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ c.val _ q146 q148 q147 :); have q150 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q148 :); have q151 := (@Transfer.Prog.fits q145.stage
        ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (fun ρ => Shape.Code.shape (Shape.code ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) c.val) q8 (fun i => ⟨⟨PUnit.unit, q143 (q145.run i)⟩, q146 i⟩) q149 q150 :); (Transfer.doneBase q145.stage _ q151 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q142 _ _ _ _
        (@Transfer.Prog.models_push q142 (PUnit.{1}) _ q4 _ z.f _ q143 (@Transfer.Prog.models_empty q142) q144)) q152 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q142 (Type 2) Frame) q154 :)
      have q182 := fun (q159 : ShelfModel.Stage) => have q180 := (fun (q160 : ShelfModel.Sample → Frame) (q161 : Rep q159 z.f q160) => have q178 := (fun (q162 : Reidx q159) (q163 : (i : ShelfModel.Sample) → Shape (q160 (q162.run i)).g)
        (q164 : Rep q162.stage b.val q163) => have q165 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q160 (q162.run i)) (@Transfer.Prog.models_empty q162.stage) (Rep.reidx q161 q162) :);
        have q166 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ q163 q165 q164 :); have q167 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q166 :); have q177 := (fun (q168 : Reidx q162.stage)
        (q169 : (i : ShelfModel.Sample) → Bundle (q160 (q162.run (q168.run i))).C (q163 (q168.run i))) (q170 : Rep q168.stage y q169) => have q171 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q160 (q162.run
        (q168.run i))) (@Transfer.Prog.models_empty q168.stage) (Rep.reidx (Rep.reidx q161 q162) q168) :); have q172 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ (fun i => q163 (q168.run i)) q171
        (@Rep.reidx _ q8 _ b.val q163 q164 q168) :); have q173 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) q47 _ y _ q169 q172 q170 :); have q174 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _
        ((fogReg y).val) _ (fun i => fog (q160 (q162.run (q168.run i))) (q169 i)) q171 (@Transfer.Prog.rep_read _ _ _ _ _ q8 (Transfer.doneClose _ _ q136) _ q173) :); have q175 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Bundle ρ.1.2.C ρ.2) _ _ q174 :); have q176 := (@Transfer.Prog.fits q168.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ => Bundle ρ.1.1.2.C (SlotList.bundle ρ.1.1.2.C (list ρ.1.1.2 ρ.2)))
        (fun ρ => pack ρ.1.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) q47 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) b.val) y) (Input.Ore z (fogReg y)) (fun i => ⟨⟨⟨PUnit.unit, q160 (q162.run (q168.run i))⟩, q163 (q168.run i)⟩, q169 i⟩) q173 q175 :);
        (Transfer.doneBase q168.stage _ q176 :) :); (Transfer.discharge _ _ q47 _ _ q167 q177 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q159 _ _ _ _ (@Transfer.Prog.models_push q159 (PUnit.{1}) _ q4 _ z.f _ q160
        (@Transfer.Prog.models_empty q159) q161)) q178 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q159 (Type 2) Frame) q180 :)
      have q226 := Input.pairShape._proof_1 z ((codeReg a).val) ((fogReg y).val)
      let q236 := Input.Map z (Input.pair z (codeReg a) (fogReg y)) (codeReg c)
      let q240 := Arr (Input.Ω z) q236
      have q251 := fun (q185 : ShelfModel.Stage) => have q249 := (fun (q186 : ShelfModel.Sample → Frame) (q187 : Rep q185 z.f q186) => have q247 := (fun (q188 : Reidx q185) (q189 : (i : ShelfModel.Sample) → Shape (q186 (q188.run i)).g)
        (q190 : Rep q188.stage b.val q189) => have q191 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q186 (q188.run i)) (@Transfer.Prog.models_empty q188.stage) (Rep.reidx q187 q188) :);
        have q192 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ q189 q191 q190 :); have q193 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q192 :); have q246 := (fun (q194 : Reidx q188.stage)
        (q195 : (i : ShelfModel.Sample) → Bundle (q186 (q188.run (q194.run i))).C (q189 (q194.run i))) (q196 : Rep q194.stage y q195) => have q244 := (fun (q197 : Reidx q194.stage) (q198 : (i : ShelfModel.Sample) → Shape (q186 (q188.run
        (q194.run (q197.run i)))).g) (q199 : Rep q197.stage a.val q198) => have q200 := (Rep.reidx (Rep.reidx (Rep.reidx q187 q188) q194) q197 :); have q201 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q186
        (q188.run (q194.run (q197.run i)))) (@Transfer.Prog.models_empty q197.stage) q200 :); have q202 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q201 :); have q243 := (fun (q203 : Reidx q197.stage)
        (q204 : (i : ShelfModel.Sample) → Shape (q186 (q188.run (q194.run (q197.run (q203.run i))))).g) (q205 : Rep q203.stage c.val q204) => have q206 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
        (Input.Ω z) _ (fun i => (q186 (q188.run (q194.run (q197.run (q203.run i))))).roll.Ω) (@Transfer.Prog.models_empty q203.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
        (@Transfer.Prog.models_empty q203.stage) (@Rep.reidx _ q4 _ z.f _ q200 q203))) :); have q207 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q186 (q188.run (q194.run (q197.run (q203.run i)))))
        (@Transfer.Prog.models_empty q203.stage) (Rep.reidx q200 q203) :); have q208 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q198 (q203.run i)) q207 (Rep.reidx q199 q203) :); have q209 := (Rep.reidx
        (@Rep.reidx _ q8 _ b.val _ (@Rep.reidx _ q8 _ b.val q189 q190 q194) q197) q203 :); have q210 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q189 (q194.run (q197.run (q203.run i)))) q208 q209 :);
        have q211 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q210 :); have q212 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ ((Input.pair z a b).val) _ (fun i => Shape.prod (q198
        (q203.run i)) (q189 (q194.run (q197.run (q203.run i))))) q207 q211 :); have q213 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ c.val _ q204 q212 q205 :); have q214 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Shape.Hom ρ.1.2 ρ.2) _ _ q213 :); have q215 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q89 _ (fun i => Shape.Hom (Shape.prod (q198 (q203.run i)) (q189 (q194.run (q197.run (q203.run i)))))
        (q204 i)) q206 q214 :); have q216 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q215 :); have q242 := (fun (q217 : Reidx q203.stage) (q218 : (i : ShelfModel.Sample) → (q186 (q188.run (q194.run (q197.run (q203.run
        (q217.run i)))))).roll.Ω → Shape.Hom (Shape.prod (q198 (q203.run (q217.run i))) (q189 (q194.run (q197.run (q203.run (q217.run i)))))) (q204 (q217.run i))) (q219 : Rep q217.stage test q218) =>
        have q220 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q186 (q188.run (q194.run (q197.run (q203.run (q217.run i)))))) (@Transfer.Prog.models_empty q217.stage) (@Rep.reidx _ q4 _ z.f _
        (Rep.reidx q200 q203) q217) :); have q221 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q198 (q203.run (q217.run i))) q220 (Rep.reidx (Rep.reidx q199 q203) q217) :);
        have q222 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q189 (q194.run (q197.run (q203.run (q217.run i))))) q221 (Rep.reidx q209 q217) :); have q223 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.1.2.g) q8 _ c.val _ (fun i => q204 (q217.run i)) q222 (@Rep.reidx _ q8 _ c.val q204 q205 q217) :); have q224 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) q47 _ y _ (fun i => q195 (q197.run (q203.run
        (q217.run i)))) q223 (@Rep.reidx _ q47 _ y _ (@Rep.reidx _ q47 _ y _ (@Rep.reidx _ q47 _ y q195 q196 q197) q203) q217) :); have q225 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2.roll.Ω → Shape.Hom
        (Shape.prod ρ.1.1.1.2 ρ.1.1.2) ρ.1.2) q95 _ test _ q218 q224 q219 :); have q227 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ (fun i => q189 (q194.run (q197.run (q203.run (q217.run i))))) q220
        (Rep.reidx q209 q217) :); have q228 := (Rep.reidx (@Rep.reidx _ q47 _ y _ (@Rep.reidx _ q47 _ y q195 q196 q197) q203) q217 :); have q229 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) q47 _ y _ (fun i => q195
        (q197.run (q203.run (q217.run i)))) q227 q228 :); have q230 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q136) _ q229 :); have q231 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ ((codeReg a).val) _
        (fun i => Shape.Code.shape (Shape.code (q198 (q203.run (q217.run i))))) q220 (@Transfer.Prog.rep_read _ _ _ _ _ q8 (Transfer.doneClose _ _ q110) _ q221) :); have q232 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _
        ((fogReg y).val) _ (fun i => fog (q186 (q188.run (q194.run (q197.run (q203.run (q217.run i)))))) (q195 (q197.run (q203.run (q217.run i))))) q231 q230 :); have q233 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _
        ((Input.pair z (codeReg a) (fogReg y)).val) _ (fun i => Shape.prod (Shape.Code.shape (Shape.code (q198 (q203.run (q217.run i))))) (fog (q186 (q188.run (q194.run (q197.run (q203.run (q217.run i)))))) (q195 (q197.run (q203.run
        (q217.run i)))))) q220 (Transfer.Prog.rep_read _ _ _ _ _ q226 _ q232) :); have q234 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ ((codeReg c).val) _ (fun i => Shape.Code.shape (Shape.code (q204 (q217.run i)))) q233
        (@Transfer.Prog.rep_read _ _ _ _ _ q8 (Transfer.doneClose _ _ q156) _ (@Transfer.Prog.models_push _ _ _ q8 _ c.val _ _ q220 (@Rep.reidx _ q8 _ c.val q204 q205 q217))) :); have q235 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Shape.Hom ρ.1.2 ρ.2) _ _ q234 :); have q237 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.Ω z) _ (fun i => (q186 (q188.run (q194.run (q197.run (q203.run (q217.run i)))))).roll.Ω)
        (@Transfer.Prog.models_empty q217.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q220) :); have q238 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q236 _ (fun i => Shape.Hom (Shape.prod (Shape.Code.shape
        (Shape.code (q198 (q203.run (q217.run i))))) (fog (q186 (q188.run (q194.run (q197.run (q203.run (q217.run i)))))) (q195 (q197.run (q203.run (q217.run i)))))) (Shape.Code.shape (Shape.code (q204 (q217.run i))))) q237 q235 :);
        have q239 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q238 :); have q241 := (@Transfer.Prog.fits q217.stage
        ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Bundle ρ.1.1.1.2.C ρ.1.2) × (ρ.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod ρ.1.1.1.2 ρ.1.1.2) ρ.1.2)) (fun ρ =>
        ρ.1.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod (Shape.Code.shape (Shape.code ρ.1.1.1.1.2)) (fog ρ.1.1.1.1.1.2 ρ.1.2)) (Shape.Code.shape (Shape.code ρ.1.1.2))) (fun ρ => packed ρ.1.1.1.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Bundle ρ.1.1.1.2.C ρ.1.2) (fun ρ => ρ.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod ρ.1.1.1.2 ρ.1.1.2) ρ.1.2) q95 (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) q47 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ =>
        Shape ρ.1.1.2.g) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) a.val) b.val) c.val) y) test) q240 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q186 (q188.run (q194.run (q197.run (q203.run (q217.run i)))))⟩, q198 (q203.run (q217.run i))⟩, q189 (q194.run (q197.run (q203.run
        (q217.run i))))⟩, q204 (q217.run i)⟩, q195 (q197.run (q203.run (q217.run i)))⟩, q218 i⟩) q225 q239 :); (Transfer.doneBase q217.stage _ q241 :) :); (Transfer.discharge _ _ q95 _ _ q216 q242 :) :);
        (Transfer.discharge _ _ q8 _ _ q202 q243 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _
        (Rep.reidx q187 q188) q194))) q244 :) :); (Transfer.discharge _ _ q47 _ _ q193 q246 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q185 _ _ _ _ (@Transfer.Prog.models_push q185 (PUnit.{1}) _ q4 _ z.f _ q186
        (@Transfer.Prog.models_empty q185) q187)) q247 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q185 (Type 2) Frame) q249 :)
      have q311 := fun (q260 : ShelfModel.Stage) => have q309 := (fun (q261 : ShelfModel.Sample → Frame) (q262 : Rep q260 z.f q261) => have q307 := (fun (q263 : Reidx q260) (q264 : (i : ShelfModel.Sample) → Shape (q261 (q263.run i)).g)
        (q265 : Rep q263.stage b.val q264) => have q266 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q261 (q263.run i)) (@Transfer.Prog.models_empty q263.stage) (Rep.reidx q262 q263) :);
        have q267 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ q264 q266 q265 :); have q268 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q267 :); have q306 := (fun (q269 : Reidx q263.stage)
        (q270 : (i : ShelfModel.Sample) → Bundle (q261 (q263.run (q269.run i))).C (q264 (q269.run i))) (q271 : Rep q269.stage y q270) => have q304 := (fun (q272 : Reidx q269.stage) (q273 : (i : ShelfModel.Sample) → Shape (q261 (q263.run
        (q269.run (q272.run i)))).g) (q274 : Rep q272.stage a.val q273) => have q275 := (Rep.reidx (Rep.reidx (Rep.reidx q262 q263) q269) q272 :); have q276 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q261
        (q263.run (q269.run (q272.run i)))) (@Transfer.Prog.models_empty q272.stage) q275 :); have q277 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q276 :); have q303 := (fun (q278 : Reidx q272.stage)
        (q279 : (i : ShelfModel.Sample) → Shape (q261 (q263.run (q269.run (q272.run (q278.run i))))).g) (q280 : Rep q278.stage c.val q279) => have q281 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
        (Input.Ω z) _ (fun i => (q261 (q263.run (q269.run (q272.run (q278.run i))))).roll.Ω) (@Transfer.Prog.models_empty q278.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
        (@Transfer.Prog.models_empty q278.stage) (@Rep.reidx _ q4 _ z.f _ q275 q278))) :); have q282 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q261 (q263.run (q269.run (q272.run (q278.run i)))))
        (@Transfer.Prog.models_empty q278.stage) (Rep.reidx q275 q278) :); have q283 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q273 (q278.run i)) q282 (Rep.reidx q274 q278) :); have q284 := (Rep.reidx
        (@Rep.reidx _ q8 _ b.val _ (@Rep.reidx _ q8 _ b.val q264 q265 q269) q272) q278 :); have q285 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q264 (q269.run (q272.run (q278.run i)))) q283 q284 :);
        have q286 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q285 :); have q287 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ ((Input.pair z a b).val) _ (fun i => Shape.prod (q273
        (q278.run i)) (q264 (q269.run (q272.run (q278.run i))))) q282 q286 :); have q288 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ c.val _ q279 q287 q280 :); have q289 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Shape.Hom ρ.1.2 ρ.2) _ _ q288 :); have q290 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q89 _ (fun i => Shape.Hom (Shape.prod (q273 (q278.run i)) (q264 (q269.run (q272.run (q278.run i)))))
        (q279 i)) q281 q289 :); have q291 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q290 :); have q302 := (fun (q292 : Reidx q278.stage) (q293 : (i : ShelfModel.Sample) → (q261 (q263.run (q269.run (q272.run (q278.run
        (q292.run i)))))).roll.Ω → Shape.Hom (Shape.prod (q273 (q278.run (q292.run i))) (q264 (q269.run (q272.run (q278.run (q292.run i)))))) (q279 (q292.run i))) (q294 : Rep q292.stage test q293) =>
        have q295 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q261 (q263.run (q269.run (q272.run (q278.run (q292.run i)))))) (@Transfer.Prog.models_empty q292.stage) (@Rep.reidx _ q4 _ z.f _
        (Rep.reidx q275 q278) q292) :); have q296 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q273 (q278.run (q292.run i))) q295 (Rep.reidx (Rep.reidx q274 q278) q292) :);
        have q297 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q264 (q269.run (q272.run (q278.run (q292.run i))))) q296 (Rep.reidx q284 q292) :); have q298 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.1.2.g) q8 _ c.val _ (fun i => q279 (q292.run i)) q297 (@Rep.reidx _ q8 _ c.val q279 q280 q292) :); have q299 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) q47 _ y _ (fun i => q270 (q272.run (q278.run
        (q292.run i)))) q298 (@Rep.reidx _ q47 _ y _ (@Rep.reidx _ q47 _ y _ (@Rep.reidx _ q47 _ y q270 q271 q272) q278) q292) :); have q300 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2.roll.Ω → Shape.Hom
        (Shape.prod ρ.1.1.1.2 ρ.1.1.2) ρ.1.2) q95 _ test _ q293 q299 q294 :); have q301 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => bid ρ.1.1.1.1.1.2 ρ.1.2 ρ.2) _ q12 _ q300 (@Transfer.tr_std q292.stage Type ℝ) :);
        (Transfer.doneBase q292.stage _ q301 :) :); (Transfer.discharge _ _ q95 _ _ q291 q302 :) :); (Transfer.discharge _ _ q8 _ _ q277 q303 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx q262 q263) q269))) q304 :) :); (Transfer.discharge _ _ q47 _ _ q268 q306 :) :);
        (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q260 _ _ _ _ (@Transfer.Prog.models_push q260 (PUnit.{1}) _ q4 _ z.f _ q261 (@Transfer.Prog.models_empty q260) q262)) q307 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q260 (Type 2) Frame) q309 :)
      have q339 := fun (q1 : ShelfModel.Stage) => have q337 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q335 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Shape (q2 (q5.run i)).g)
        (q7 : Rep q5.stage a.val q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.models_push _
        (fun ρ => Shape ρ.2.g) q8 _ a.val _ q6 q9 q7 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z a.val) _ q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (Input.sz z a) _ (fun i => Shape.vol
        (q6 i)) (@Transfer.Prog.models_empty q5.stage) q11 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.Gbig._proof_1 z) _ q9 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (Input.Gbig z) _ (fun i => Nat.cast
        (q2 (q5.run i)).s.G) q13 q14 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q334 := (fun (q17 : Reidx q5.stage) (q18 : ∀ (i : ShelfModel.Sample), Shape.vol (q6 (q17.run i)) ≤ Nat.cast (q2
        (q5.run (q17.run i))).s.G) => have q332 := (fun (q19 : Reidx q17.stage) (q20 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q17.run (q19.run i)))).g) (q21 : Rep q19.stage b.val q20) => have q22 := (Transfer.Prog.models_push _
        (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q17.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q17) q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.2.g) q8 _ b.val _ q20 q22 q21 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.vol._proof_1 z b.val) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (Input.sz z b) _ (fun i => Shape.vol (q20 i))
        (@Transfer.Prog.models_empty q19.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (Input.Gbig z) _ (fun i => Nat.cast (q2 (q5.run (q17.run (q19.run i)))).s.G) q25 (@Transfer.Prog.rep_read _ _ _ _ _ q12
        (Input.Gbig._proof_1 z) _ q22) :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q26 :); have q331 := (fun (q28 : Reidx q19.stage) (q29 : ∀ (i : ShelfModel.Sample), Shape.vol (q20 (q28.run i)) ≤ Nat.cast (q2
        (q5.run (q17.run (q19.run (q28.run i))))).s.G) => have q329 := (fun (q30 : Reidx q28.stage) (q31 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q17.run (q19.run (q28.run (q30.run i)))))).g) (q32 : Rep q30.stage c.val q31) =>
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q17.run (q19.run (q28.run (q30.run i)))))) (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q17) q19) q28) q30) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ c.val _ q31 q33 q32 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _
        (Input.vol._proof_1 z c.val) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (Input.sz z c) _ (fun i => Shape.vol (q31 i)) (@Transfer.Prog.models_empty q30.stage) q35 :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (Input.Gbig z) _ (fun i => Nat.cast (q2 (q5.run (q17.run (q19.run (q28.run (q30.run i)))))).s.G) q36 (@Transfer.Prog.rep_read _ _ _ _ _ q12
        (Input.Gbig._proof_1 z) _ q33) :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q37 :); have q78 := (Rep.reidx (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val _
        (@Rep.reidx _ q8 _ a.val q6 q7 q17) q19) q28) q30 :); have q328 := (fun (q39 : Reidx q30.stage) (q40 : ∀ (i : ShelfModel.Sample), Shape.vol (q31 (q39.run i)) ≤ Nat.cast (q2 (q5.run (q17.run (q19.run (q28.run (q30.run
        (q39.run i))))))).s.G) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q17.run (q19.run (q28.run (q30.run (q39.run i))))))) (@Transfer.Prog.models_empty q39.stage)
        (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q17) q19) q28) q30) q39) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ (fun i =>
        q20 (q28.run (q30.run (q39.run i)))) q41 (@Rep.reidx _ q8 _ b.val _ (@Rep.reidx _ q8 _ b.val _ (@Rep.reidx _ q8 _ b.val q20 q21 q28) q30) q39) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q42 :);
        have q327 := (fun (q44 : Reidx q39.stage) (q45 : (i : ShelfModel.Sample) → Bundle (q2 (q5.run (q17.run (q19.run (q28.run (q30.run (q39.run (q44.run i)))))))).C (q20 (q28.run (q30.run (q39.run (q44.run i))))))
        (q46 : Rep q44.stage y q45) => have q48 := (Rep.reidx (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q17) q19) q28) q30) q39) q44 :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q17.run (q19.run (q28.run (q30.run (q39.run (q44.run i)))))))) (@Transfer.Prog.models_empty q44.stage) q48 :); have q50 := (Rep.reidx
        (@Rep.reidx _ q8 _ b.val _ (@Rep.reidx _ q8 _ b.val _ (@Rep.reidx _ q8 _ b.val q20 q21 q28) q30) q39) q44 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ (fun i => q20 (q28.run (q30.run (q39.run
        (q44.run i))))) q49 q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) q47 _ y _ q45 q51 q46 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.countOre._proof_1 z b y) _ q52 :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (Input.countOre z y) _ (fun i => Nat.cast (SlotList.size (q45 i).l)) (@Transfer.Prog.models_empty q44.stage) q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q12 _ (Input.Gbig z) _ (fun i => Nat.cast (q2 (q5.run (q17.run (q19.run (q28.run (q30.run (q39.run (q44.run i)))))))).s.G) q54 (@Transfer.Prog.rep_read _ _ _ _ _ q12 (Input.Gbig._proof_1 z) _ q49) :);
        have q56 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q55 :); have q326 := (fun (q57 : Reidx q44.stage) (q58 : ∀ (i : ShelfModel.Sample), LE.le (α := ℝ) (Nat.cast (SlotList.size (W := Catalog.Key (g := (q2 (q5.run
        (q17.run (q19.run (q28.run (q30.run (q39.run (q44.run (q57.run i))))))))).g) (q2 (q5.run (q17.run (q19.run (q28.run (q30.run (q39.run (q44.run (q57.run i))))))))).C) (Bundle.l (q45 (q57.run i))))) (Nat.cast (q2 (q5.run (q17.run
        (q19.run (q28.run (q30.run (q39.run (q44.run (q57.run i))))))))).s.G)) => have q79 := (Rep.reidx (Rep.reidx (Rep.reidx q78 q39) q44) q57 :); have q324 := (fun (q59 : Reidx q57.stage) (q60 : (i : ShelfModel.Sample) → (q2 (q5.run
        (q17.run (q19.run (q28.run (q30.run (q39.run (q44.run (q57.run (q59.run i)))))))))).C.Key → Prop) (q61 : Rep q59.stage r.book q60) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q17.run
        (q19.run (q28.run (q30.run (q39.run (q44.run (q57.run (q59.run i)))))))))) (@Transfer.Prog.models_empty q59.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q48 q57) q59) :); have q63 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2.C.Key → Prop) (Book z) _ r.book _ q60 q62 q61 :); have q64 := (Transfer.Prog.tr_readProp _ (fun ρ => Inv.Palette.Rich ρ.1.2.extra ρ.2) _ _ q63 :); have q86 := (Rep.reidx (@Rep.reidx _ q8 _ c.val _
        (@Rep.reidx _ q8 _ c.val _ (@Rep.reidx _ q8 _ c.val q31 q32 q39) q44) q57) q59 :); have q323 := (fun (q65 : Reidx q59.stage) (q66 : ∀ (i : ShelfModel.Sample), Inv.Palette.Rich (q2 (q5.run (q17.run (q19.run (q28.run (q30.run (q39.run
        (q44.run (q57.run (q59.run (q65.run i))))))))))).extra (q60 (q65.run i))) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q17.run (q19.run (q28.run (q30.run (q39.run (q44.run (q57.run
        (q59.run (q65.run i))))))))))) (@Transfer.Prog.models_empty q65.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q48 q57) q59) q65) :); have q68 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.2.g) q8 _ b.val _ (fun i => q20 (q28.run (q30.run (q39.run (q44.run (q57.run (q59.run (q65.run i)))))))) q67 (@Rep.reidx _ q8 _ b.val _ (@Rep.reidx _ q8 _ b.val _ (@Rep.reidx _ q8 _ b.val _ q50 q57) q59) q65) :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) q47 _ y _ (fun i => q45 (q57.run (q59.run (q65.run i)))) q68 (@Rep.reidx _ q47 _ y _ (@Rep.reidx _ q47 _ y _ (@Rep.reidx _ q47 _ y q45 q46 q57) q59) q65) :);
        have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.C.Key → Prop) (Book z) _ r.book _ (fun i => q60 (q65.run i)) q69 (@Rep.reidx _ _ _ r.book q60 q61 q65) :); have q71 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (i : ρ.1.2.l.I), ρ.2 (ρ.1.2.l.slot i)) _ _ q70 :); have q322 := (fun (q72 : Reidx q65.stage) (q73 : ∀ (i : ShelfModel.Sample) (i_1 : (q45 (q57.run (q59.run (q65.run (q72.run i))))).l.I), q60 (q65.run (q72.run i)) ((q45 (q57.run
        (q59.run (q65.run (q72.run i))))).l.slot i_1)) => have q74 := (Rep.reidx (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q48 q57) q59) q65) q72 :); have q75 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) q4 _ z.f _ (fun i => q2 (q5.run (q17.run (q19.run (q28.run (q30.run (q39.run (q44.run (q57.run (q59.run (q65.run (q72.run i)))))))))))) (@Transfer.Prog.models_empty q72.stage) q74 :); have q76 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.2.roll.Ω) _ _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.Ω z) _ (fun i => (q2 (q5.run (q17.run (q19.run (q28.run (q30.run (q39.run (q44.run (q57.run (q59.run
        (q65.run (q72.run i)))))))))))).roll.Ω) (@Transfer.Prog.models_empty q72.stage) q76 :); have q80 := (Rep.reidx (Rep.reidx (Rep.reidx q79 q59) q65) q72 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _
        (fun i => q6 (q17.run (q19.run (q28.run (q30.run (q39.run (q44.run (q57.run (q59.run (q65.run (q72.run i))))))))))) q75 q80 :); have q82 := (Rep.reidx (@Rep.reidx _ q8 _ b.val _ (@Rep.reidx _ q8 _ b.val _
        (@Rep.reidx _ q8 _ b.val _ q50 q57) q59) q65) q72 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q20 (q28.run (q30.run (q39.run (q44.run (q57.run (q59.run (q65.run
        (q72.run i))))))))) q81 q82 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ ((Input.pair z a b).val) _
        (fun i => Shape.prod (q6 (q17.run (q19.run (q28.run (q30.run (q39.run (q44.run (q57.run (q59.run (q65.run (q72.run i))))))))))) (q20 (q28.run (q30.run (q39.run (q44.run (q57.run (q59.run (q65.run (q72.run i)))))))))) q75 q84 :);
        have q87 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ c.val _ (fun i => q31 (q39.run (q44.run (q57.run (q59.run (q65.run (q72.run i))))))) q85 (Rep.reidx (Rep.reidx q86 q65) q72) :);
        have q88 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q87 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q89 _ (fun i => Shape.Hom (Shape.prod (q6 (q17.run (q19.run
        (q28.run (q30.run (q39.run (q44.run (q57.run (q59.run (q65.run (q72.run i))))))))))) (q20 (q28.run (q30.run (q39.run (q44.run (q57.run (q59.run (q65.run (q72.run i)))))))))) (q31 (q39.run (q44.run (q57.run (q59.run (q65.run
        (q72.run i)))))))) q77 q88 :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q90 :); have q137 := (Rep.reidx (@Rep.reidx _ q47 _ y _ (@Rep.reidx _ q47 _ y _ (@Rep.reidx _ q47 _ y q45 q46 q57) q59) q65) q72 :);
        have q321 := (fun (q92 : Reidx q72.stage) (q93 : (i : ShelfModel.Sample) → (q2 (q5.run (q17.run (q19.run (q28.run (q30.run (q39.run (q44.run (q57.run (q59.run (q65.run (q72.run (q92.run i))))))))))))).roll.Ω → Shape.Hom (Shape.prod
        (q6 (q17.run (q19.run (q28.run (q30.run (q39.run (q44.run (q57.run (q59.run (q65.run (q72.run (q92.run i)))))))))))) (q20 (q28.run (q30.run (q39.run (q44.run (q57.run (q59.run (q65.run (q72.run (q92.run i))))))))))) (q31 (q39.run
        (q44.run (q57.run (q59.run (q65.run (q72.run (q92.run i))))))))) (q94 : Rep q92.stage test q93) => have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q110) _ (@Transfer.Prog.models_push _ _ _ q8 _ a.val _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _ q74 q92)) (@Rep.reidx _ q8 _ a.val _ q80 q92)) :); have q112 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) q4 _ z.f _ (fun i => q2 (q5.run (q17.run (q19.run (q28.run (q30.run (q39.run (q44.run (q57.run (q59.run (q65.run (q72.run (q92.run i))))))))))))) (@Transfer.Prog.models_empty q92.stage) (@Rep.reidx _ q4 _ z.f _ q74 q92) :);
        have q113 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ ((codeReg a).val) _ (fun i => Shape.Code.shape (Shape.code (q6 (q17.run (q19.run (q28.run (q30.run (q39.run (q44.run (q57.run (q59.run (q65.run (q72.run
        (q92.run i)))))))))))))) q112 q111 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ (fun i => q20 (q28.run (q30.run (q39.run (q44.run (q57.run (q59.run (q65.run (q72.run (q92.run i)))))))))) q112
        (@Rep.reidx _ q8 _ b.val _ q82 q92) :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) q47 _ y _ (fun i => q45 (q57.run (q59.run (q65.run (q72.run (q92.run i)))))) q138 (Rep.reidx q137 q92) :);
        have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q136) _ q139 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ ((fogReg y).val) _ (fun i => fog (q2 (q5.run (q17.run (q19.run (q28.run
        (q30.run (q39.run (q44.run (q57.run (q59.run (q65.run (q72.run (q92.run i))))))))))))) (q45 (q57.run (q59.run (q65.run (q72.run (q92.run i))))))) q113 q140 :); have q157 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q156) _ (@Transfer.Prog.models_push _ _ _ q8 _ c.val _ _ q112 (@Rep.reidx _ q8 _ c.val _ (Rep.reidx (Rep.reidx q86 q65) q72) q92)) :); have q158 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q8 _
        ((codeReg c).val) _ (fun i => Shape.Code.shape (Shape.code (q31 (q39.run (q44.run (q57.run (q59.run (q65.run (q72.run (q92.run i)))))))))) q141 q157 :); have q183 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q182) _ q139 :); have q184 := (@Transfer.Prog.models_push q92.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) (Input.Ore z
        (fogReg y)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q8
        (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (codeReg a).val) (fogReg y).val) (codeReg c).val) (packet y) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q17.run (q19.run (q28.run (q30.run (q39.run (q44.run (q57.run (q59.run (q65.run (q72.run (q92.run i))))))))))))⟩, Shape.Code.shape (Shape.code (q6 (q17.run (q19.run (q28.run (q30.run (q39.run (q44.run
        (q57.run (q59.run (q65.run (q72.run (q92.run i)))))))))))))⟩, fog (q2 (q5.run (q17.run (q19.run (q28.run (q30.run (q39.run (q44.run (q57.run (q59.run (q65.run (q72.run (q92.run i))))))))))))) (q45 (q57.run (q59.run (q65.run (q72.run
        (q92.run i))))))⟩, Shape.Code.shape (Shape.code (q31 (q39.run (q44.run (q57.run (q59.run (q65.run (q72.run (q92.run i)))))))))⟩) (fun i => pack (q2 (q5.run (q17.run (q19.run (q28.run (q30.run (q39.run (q44.run (q57.run (q59.run
        (q65.run (q72.run (q92.run i))))))))))))) (q45 (q57.run (q59.run (q65.run (q72.run (q92.run i))))))) q158 q183 :); have q252 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q17.run (q19.run (q28.run
        (q30.run (q39.run (q44.run (q57.run (q59.run (q65.run (q72.run (q92.run i)))))))))))) q112 (@Rep.reidx _ q8 _ a.val _ q80 q92) :); have q253 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ b.val _ (fun i => q20
        (q28.run (q30.run (q39.run (q44.run (q57.run (q59.run (q65.run (q72.run (q92.run i)))))))))) q252 (Rep.reidx q82 q92) :); have q254 := (Rep.reidx (Rep.reidx (Rep.reidx q86 q65) q72) q92 :); have q255 := (Transfer.Prog.models_push _
        (fun ρ => Shape ρ.1.1.2.g) q8 _ c.val _ (fun i => q31 (q39.run (q44.run (q57.run (q59.run (q65.run (q72.run (q92.run i)))))))) q253 q254 :); have q256 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) q47 _ y _
        (fun i => q45 (q57.run (q59.run (q65.run (q72.run (q92.run i)))))) q255 (Rep.reidx q137 q92) :); have q257 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2.roll.Ω → Shape.Hom
        (Shape.prod ρ.1.1.1.2 ρ.1.1.2) ρ.1.2) q95 _ test _ q93 q256 q94 :); have q258 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q251) _ q257 :); have q259 := (@Transfer.Prog.models_push q92.stage
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Bundle ρ.1.1.1.2.C ρ.1.2) (fun ρ => ρ.1.1.1.1.2.roll.Ω → Shape.Hom (Shape.prod ρ.1.1.1.2 ρ.1.1.2) ρ.1.2) q240 (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) (Input.Ore z (fogReg y)) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q8 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (codeReg a).val) (fogReg y).val) (codeReg c).val) (packet y)) (hpacked y test) (fun i =>
        ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q17.run (q19.run (q28.run (q30.run (q39.run (q44.run (q57.run (q59.run (q65.run (q72.run (q92.run i))))))))))))⟩, Shape.Code.shape (Shape.code (q6 (q17.run (q19.run (q28.run (q30.run (q39.run (q44.run
        (q57.run (q59.run (q65.run (q72.run (q92.run i)))))))))))))⟩, fog (q2 (q5.run (q17.run (q19.run (q28.run (q30.run (q39.run (q44.run (q57.run (q59.run (q65.run (q72.run (q92.run i))))))))))))) (q45 (q57.run (q59.run (q65.run (q72.run
        (q92.run i))))))⟩, Shape.Code.shape (Shape.code (q31 (q39.run (q44.run (q57.run (q59.run (q65.run (q72.run (q92.run i)))))))))⟩, pack (q2 (q5.run (q17.run (q19.run (q28.run (q30.run (q39.run (q44.run (q57.run (q59.run (q65.run
        (q72.run (q92.run i))))))))))))) (q45 (q57.run (q59.run (q65.run (q72.run (q92.run i))))))⟩) (fun i => packed (q2 (q5.run (q17.run (q19.run (q28.run (q30.run (q39.run (q44.run (q57.run (q59.run (q65.run (q72.run
        (q92.run i))))))))))))) (q45 (q57.run (q59.run (q65.run (q72.run (q92.run i)))))) (q93 i)) q184 q258 :); have q312 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q311) _ q257 :);
        have q313 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (tender y test) _ (fun i => bid (q2 (q5.run (q17.run (q19.run (q28.run (q30.run (q39.run (q44.run (q57.run (q59.run (q65.run (q72.run (q92.run i))))))))))))) (q45 (q57.run
        (q59.run (q65.run (q72.run (q92.run i)))))) (q93 i)) q259 q312 :); have q314 := (Transfer.Prog.tr_readProp _ (fun ρ => Posted ρ.1.1.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q313 :);
        have q319 : (∀ (q315 : ShelfModel.Sample), Posted (q2 (q5.run (q17.run (q19.run (q28.run (q30.run (q39.run (q44.run (q57.run (q59.run (q65.run (q72.run (q92.run q315))))))))))))) (pack (q2 (q5.run (q17.run (q19.run (q28.run (q30.run
          (q39.run (q44.run (q57.run (q59.run (q65.run (q72.run (q92.run q315))))))))))))) (q45 (q57.run (q59.run (q65.run (q72.run (q92.run q315))))))) (packed (q2 (q5.run (q17.run (q19.run (q28.run (q30.run (q39.run (q44.run (q57.run
          (q59.run (q65.run (q72.run (q92.run q315))))))))))))) (q45 (q57.run (q59.run (q65.run (q72.run (q92.run q315)))))) (q93 q315)) (bid (q2 (q5.run (q17.run (q19.run (q28.run (q30.run (q39.run (q44.run (q57.run (q59.run (q65.run
          (q72.run (q92.run q315))))))))))))) (q45 (q57.run (q59.run (q65.run (q72.run (q92.run q315)))))) (q93 q315))) := (fun (q315 : ShelfModel.Sample) => let q316 := (q44.run (q57.run (q59.run (q65.run (q72.run (q92.run q315))))) :);
        let q317 := (q30.run (q39.run q316) :); (q0 _ _ (q18 (q19.run (q28.run q317))) _ (q29 q317) _ (q40 q316) _ (q58 (q59.run (q65.run (q72.run (q92.run q315))))) _ (q66 (q72.run (q92.run q315))) (q73 (q92.run q315)) (q93 q315) :) :);
        have q320 := (Transfer.finish (hposted (packet y) (hpacked y test) (tender y test)) _ q314 q319 :); (Transfer.doneBase q92.stage _ q320 :) :); (Transfer.discharge _ _ q95 _ _ q91 q321 :) :);
        (Transfer.dischargeProof _ _ _ he _ q71 q322 :) :); (Transfer.dischargeProof _ _ _ rich _ q64 q323 :) :); (Transfer.discharge _ _ (Book z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _ q48 q57))) q324 :) :); (Transfer.dischargeProof _ _ _ hs _ q56 q326 :) :); (Transfer.discharge _ _ q47 _ _ q43 q327 :) :);
        (Transfer.dischargeProof _ _ _ vc _ q38 q328 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q17) q19) q28))) q329 :) :); (Transfer.dischargeProof _ _ _ vb _ q27 q331 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx q3 q5) q17))) q332 :) :); (Transfer.dischargeProof _ _ _ va _ q16 q334 :) :);
        (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q335 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q337 :)
      exact Transfer.doneClose _ _ q339); clear y test hposted_tender hy he va vb vc hs rich; intro capture capture va capture vb capture vc y hs capture rich he test)
  exact posted_bid _ _ _ rich va vb vc hs he

variable (m : Mill z) [z.G.Small z.Ω]

omit [z.G.Small z.Ω] in
private theorem image_encode_dim (U : m.C.Zone a) :
    (U.image (encode a)).dim = U.dim :=
  dim_isWeight.image_retract U _ _ (decode_encode a)

theorem score_packed (hy : z.Fine y) (U : m.C.Zone a) (r : z.G.R) :
    score m (packet y) (hpacked y test) (U.image (encode a)) r =
    score m y test U r := by
  have hp : (m.ingot y).image (fogEncode y) = m.ingot (packet y) :=
    m.proj_ingot hy _ (by (suffices q0 : ∀ (capture : Frame), ∀ (x13 : Shape capture.g), ∀ (x14 : Bundle capture.C x13), @Projects capture.g capture.C x13 (fog capture x14) x14 (pack capture x14) ((packIso capture x14).toLinearMap) from (by
                              set_option backward.isDefEq.respectTransparency false in
                              let q4 := fixed Frame
                              let q8 := Input.shapes z
                              let q15 := Input.Ore z b
                              let q32 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) b.val
                              let q33 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) q15 q32 y
                              have q40 := fun (q16 : ShelfModel.Stage) => have q38 := (fun (q17 : ShelfModel.Sample → Frame) (q18 : Rep q16 z.f q17) => have q36 := (fun (q19 : Reidx q16) (q20 : (i : ShelfModel.Sample) → Shape (q17
                                (q19.run i)).g) (q21 : Rep q19.stage b.val q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q17 (q19.run i)) (@Transfer.Prog.models_empty q19.stage)
                                (Rep.reidx q18 q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ q20 q22 q21 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q23 :);
                                have q35 := (fun (q25 : Reidx q19.stage) (q26 : (i : ShelfModel.Sample) → Bundle (q17 (q19.run (q25.run i))).C (q20 (q25.run i))) (q27 : Rep q25.stage y q26) => have q28 := (Transfer.Prog.models_push _
                                (fun ρ => Frame) q4 _ z.f _ (fun i => q17 (q19.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q18 q19) q25) :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
                                Shape ρ.2.g) q8 _ b.val _ (fun i => q20 (q25.run i)) q28 (@Rep.reidx _ q8 _ b.val q20 q21 q25) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) q15 _ y _ q26 q29 q27 :);
                                have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q28 :); have q34 := (@Transfer.Prog.fits q25.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ =>
                                Shape ρ.1.1.2.g) (fun ρ => fog ρ.1.1.2 ρ.2) q33 q8 (fun i => ⟨⟨⟨PUnit.unit, q17 (q19.run (q25.run i))⟩, q20 (q25.run i)⟩, q26 i⟩) q30 q31 :); (Transfer.doneBase q25.stage _ q34 :) :);
                                (Transfer.discharge _ _ q15 _ _ q24 q35 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q16 _ _ _ _ (@Transfer.Prog.models_push q16 (PUnit.{1}) _ q4 _ z.f _ q17
                                (@Transfer.Prog.models_empty q16) q18)) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type 2) Frame) q38 :)
                              have q70 := fun (q47 : ShelfModel.Stage) => have q68 := (fun (q48 : ShelfModel.Sample → Frame) (q49 : Rep q47 z.f q48) => have q66 := (fun (q50 : Reidx q47) (q51 : (i : ShelfModel.Sample) → Shape (q48
                                (q50.run i)).g) (q52 : Rep q50.stage b.val q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q48 (q50.run i)) (@Transfer.Prog.models_empty q50.stage)
                                (Rep.reidx q49 q50) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ q51 q53 q52 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q54 :);
                                have q65 := (fun (q56 : Reidx q50.stage) (q57 : (i : ShelfModel.Sample) → Bundle (q48 (q50.run (q56.run i))).C (q51 (q56.run i))) (q58 : Rep q56.stage y q57) => have q59 := (Transfer.Prog.models_push _
                                (fun ρ => Frame) q4 _ z.f _ (fun i => q48 (q50.run (q56.run i))) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx (Rep.reidx q49 q50) q56) :); have q60 := (Transfer.Prog.models_push _ (fun ρ =>
                                Shape ρ.2.g) q8 _ b.val _ (fun i => q51 (q56.run i)) q59 (@Rep.reidx _ q8 _ b.val q51 q52 q56) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) q15 _ y _ q57 q60 q58 :);
                                have q62 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ ((fogReg y).val) _ (fun i => fog (q48 (q50.run (q56.run i))) (q57 i)) q59 (@Transfer.Prog.rep_read _ _ _ _ q33 q8
                                (Transfer.doneClose _ _ q40) _ q61) :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q62 :); have q64 := (@Transfer.Prog.fits q56.stage
                                ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ => Bundle ρ.1.1.2.C (SlotList.bundle ρ.1.1.2.C (list ρ.1.1.2 ρ.2))) (fun ρ => pack ρ.1.1.2 ρ.2) q33 (Input.Ore z (fogReg y))
                                (fun i => ⟨⟨⟨PUnit.unit, q48 (q50.run (q56.run i))⟩, q51 (q56.run i)⟩, q57 i⟩) q61 q63 :); (Transfer.doneBase q56.stage _ q64 :) :); (Transfer.discharge _ _ q15 _ _ q55 q65 :) :);
                                (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q47 _ _ _ _ (@Transfer.Prog.models_push q47 (PUnit.{1}) _ q4 _ z.f _ q48 (@Transfer.Prog.models_empty q47) q49)) q66 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 (Type 2) Frame) q68 :)
                              let q72 := Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) q15 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g)
                                (fun ρ => Shape ρ.1.2.g) q8 q32 (fogReg y).val) y
                              have q97 := fun (q74 : ShelfModel.Stage) => have q95 := (fun (q75 : ShelfModel.Sample → Frame) (q76 : Rep q74 z.f q75) => have q93 := (fun (q77 : Reidx q74) (q78 : (i : ShelfModel.Sample) → Shape (q75
                                (q77.run i)).g) (q79 : Rep q77.stage b.val q78) => have q80 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q75 (q77.run i)) (@Transfer.Prog.models_empty q77.stage)
                                (Rep.reidx q76 q77) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ q78 q80 q79 :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q81 :);
                                have q92 := (fun (q83 : Reidx q77.stage) (q84 : (i : ShelfModel.Sample) → Bundle (q75 (q77.run (q83.run i))).C (q78 (q83.run i))) (q85 : Rep q83.stage y q84) => have q86 := (Transfer.Prog.models_push _
                                (fun ρ => Frame) q4 _ z.f _ (fun i => q75 (q77.run (q83.run i))) (@Transfer.Prog.models_empty q83.stage) (Rep.reidx (Rep.reidx q76 q77) q83) :); have q87 := (Transfer.Prog.models_push _ (fun ρ =>
                                Shape ρ.2.g) q8 _ b.val _ (fun i => q78 (q83.run i)) q86 (@Rep.reidx _ q8 _ b.val q78 q79 q83) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) q15 _ y _ q84 q87 q85 :);
                                have q89 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ ((fogReg y).val) _ (fun i => fog (q75 (q77.run (q83.run i))) (q84 i)) q87 (@Transfer.Prog.rep_read _ _ _ _ q33 q8
                                (Transfer.doneClose _ _ q40) _ q88) :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q89 :); have q91 := (@Transfer.Prog.fits q83.stage
                                ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle ρ.1.2.C ρ.2) (fun ρ => ρ.1.2.Sig →ₗ[Grid.𝕜 ρ.1.1.2.g] (fog ρ.1.1.2 ρ.2).Sig) (fun ρ => (packIso ρ.1.1.2 ρ.2).toLinearMap) q33 (Input.Map z b
                                (fogReg y)) (fun i => ⟨⟨⟨PUnit.unit, q75 (q77.run (q83.run i))⟩, q78 (q83.run i)⟩, q84 i⟩) q88 q90 :); (Transfer.doneBase q83.stage _ q91 :) :); (Transfer.discharge _ _ q15 _ _ q82 q92 :) :);
                                (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q74 _ _ _ _ (@Transfer.Prog.models_push q74 (PUnit.{1}) _ q4 _ z.f _ q75 (@Transfer.Prog.models_empty q74) q76)) q93 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q74 (Type 2) Frame) q95 :)
                              have q110 := fun (q1 : ShelfModel.Stage) => have q108 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q106 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Shape (q2 (q5.run i)).g)
                                (q7 : Rep q5.stage b.val q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
                                have q10 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ q6 q9 q7 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q10 :); have q105 := (fun
                                (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → Bundle (q2 (q5.run (q12.run i))).C (q6 (q12.run i))) (q14 : Rep q12.stage y q13) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _
                                (fun i => q2 (q5.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ b.val _ (fun i => q6
                                (q12.run i)) q41 (@Rep.reidx _ q8 _ b.val q6 q7 q12) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) q15 _ y _ q13 q42 q14 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _
                                (Transfer.doneClose _ _ q40) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q8 _ ((fogReg y).val) _ (fun i => fog (q2 (q5.run (q12.run i))) (q13 i)) q42 q44 :);
                                have q46 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) q15 _ y _ q13 q45 q14 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q70) _ q43 :);
                                have q73 := (@Transfer.Prog.models_push q12.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle ρ.1.1.2.C ρ.1.2) (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) (Input.Ore z
                                (fogReg y)) q72 (packet y) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run i))⟩, q6 (q12.run i)⟩, fog (q2 (q5.run (q12.run i))) (q13 i)⟩, q13 i⟩) (fun i => pack (q2 (q5.run (q12.run i))) (q13 i)) q46 q71 :);
                                have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q97) _ q43 :); have q99 := (@Transfer.Prog.models_push q12.stage
                                ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle ρ.1.1.2.C ρ.1.2) × Bundle ρ.1.1.1.2.C ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map z b (fogReg y))
                                (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle ρ.1.1.2.C ρ.1.2) (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) (Input.Ore z (fogReg y)) q72 (packet y))
                                (fogEncode y) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run i))⟩, q6 (q12.run i)⟩, fog (q2 (q5.run (q12.run i))) (q13 i)⟩, q13 i⟩, pack (q2 (q5.run (q12.run i))) (q13 i)⟩) (fun i => (packIso (q2 (q5.run
                                (q12.run i))) (q13 i)).toLinearMap) q73 q98 :); have q100 := (Transfer.Prog.tr_readProp _ (fun ρ => Projects ρ.1.1.2 ρ.1.2 ρ.2) _ _ q99 :); have q103 := (fun (q101 : ShelfModel.Sample) => q0 (q2 (q5.run
                                (q12.run q101))) (q6 (q12.run q101)) (q13 q101) :); (Transfer.doneBase q12.stage _ (Transfer.finish _ _ q100 q103) :) :); (Transfer.discharge _ _ q15 _ _ q11 q105 :) :); (Transfer.discharge _ _ q8 _ _
                                (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q106 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q108 :)
                              exact Transfer.doneClose _ _ q110); clear y score_packed hy; intro capture capture y); exact projects ..)
  unfold score
  rw [image_encode_dim,m.ht_isWeight.image_retract U (encode a) _ (decode_encode a)]
  unfold Input.gaugeAsk
  simp only [←hp, ←Zone.image_prod, ←Zone.image_comp,←natural]
  simp only [Zone.image_comp,image_encode_dim]

/-- Cash quote on all fine eligible inputs: score unchanged under
  normalization, so the quote on normalized input works on original input. -/
theorem sandwich_tender (r : Pool z) (hy : z.Fine y) (he : Eligible y r) :
    Sandwich m y test (tender y test) := by
  have t := sandwich m (fine_packet y hy) (hposted_tender y test r hy he)
  obtain ⟨W,hW⟩ := t.upper
  refine ⟨t.mod,fun U => ?_, W.image (decode a), ?_⟩
  · rw [← score_packed y test m hy]
    apply t.lower
  · rw [← score_packed y test m hy, ←Zone.image_comp, encode_decode,Zone.image_id]
    exact hW
