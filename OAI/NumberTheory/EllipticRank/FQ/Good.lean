-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.FQ.Input
public import OAI.NumberTheory.EllipticRank.Oracle.Eval

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

def Frame.smallMenu (F : Frame) : F.toPalette.Menu :=
  ⟨∅, by simp, by simp⟩

def Frame.Good (F : Frame) (w : Oracle.World) :=
  Inv.Palette.Prices F.extra F.smallMenu (F.reader.table w)

namespace Input
variable (z : Input)

def Tickets : NSA.Obj.{1} := Transfer.Prog.readType ((_ : PUnit.{1}) × Frame) (fun ρ => Inv.Palette.Ticket (delta% ρ.2).toPalette) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2))

def Needs (t : z.Tickets) : Prop :=
  Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Frame) × Inv.Palette.Ticket (delta% ρ.2).toPalette) (fun ρ => Requested (delta% (delta% ρ.1).2).book (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Inv.Palette.Ticket
    (delta% ρ.2).toPalette) (Tickets z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) t)

def Done (t : z.Tickets) (w : Oracle.Worlds) : Prop :=
  Transfer.Prog.readProp ((ρ : (_ : (_ : PUnit.{1}) × Frame) × Oracle.World) × Inv.Palette.Ticket (delta% (delta% ρ.1).2).toPalette) (fun ρ => Inv.Palette.Holds (delta% (delta% (delta% ρ.1).1).2).extra
    ((delta% (delta% (delta% ρ.1).1).2).reader.table (delta% (delta% ρ.1).2)) ((delta% (delta% (delta% ρ.1).1).2).reader.fee (delta% (delta% ρ.1).2)) (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Frame) × Oracle.World) (fun ρ =>
    Inv.Palette.Ticket (delta% (delta% ρ.1).2).toPalette) (Tickets z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Oracle.World) Oracle.Worlds (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty
    (delta% z.2)) w) t)

/-- Empty menu honored (this already gives local laws `Db.Local` for size-limited contexts of primitives). -/
def Good (w : Oracle.Worlds) : Prop :=
  Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Frame) × Oracle.World) (fun ρ => Frame.Good (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Oracle.World) Oracle.Worlds
    (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) w)

def emptyTicket : z.Tickets := Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => Inv.Palette.Ticket (delta% ρ.2).toPalette) (fun ρ => Inv.Palette.Ticket.menu (Frame.smallMenu (delta% ρ.2))) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (Tickets z) (by
                                   (set_option backward.isDefEq.respectTransparency false in
                                    have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
                                      (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Inv.Palette.Ticket ρ.2.toPalette) _ _ q4 :); have q6 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Frame)
                                      (fun ρ => Inv.Palette.Ticket ρ.2.toPalette) (fun ρ => Inv.Palette.Ticket.menu (Frame.smallMenu ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Tickets z)
                                      (fun i => ⟨PUnit.unit, q2 i⟩) q4 q5 :); (Transfer.doneBase q1 _ q6 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q7 :)
                                    exact Transfer.doneClose _ _ q9))

theorem good_iff (w : Oracle.Worlds) :
    z.Good w ↔ z.Done z.emptyTicket w := by (suffices q0 : ∀ (capture : Frame) (w : Oracle.World), Frame.Good capture w ↔ Inv.Palette.Holds capture.extra (capture.reader.table w) (capture.reader.fee w) (Inv.Palette.Ticket.menu
                                               (Frame.smallMenu capture)) from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                have q17 := fun (q9 : ShelfModel.Stage) => have q15 := (fun (q10 : ShelfModel.Sample → Frame) (q11 : Rep q9 z.f q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                  (fixed Frame) _ z.f _ q10 (@Transfer.Prog.models_empty q9) q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Inv.Palette.Ticket ρ.2.toPalette) _ _ q12 :);
                                                  have q14 := (@Transfer.Prog.fits q9 ((_ : PUnit.{1}) × Frame) (fun ρ => Inv.Palette.Ticket ρ.2.toPalette) (fun ρ => Inv.Palette.Ticket.menu (Frame.smallMenu ρ.2))
                                                  (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Tickets z) (fun i => ⟨PUnit.unit, q10 i⟩) q12 q13 :); (Transfer.doneBase q9 _ q14 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 (Type 2) Frame) q15 :)
                                                have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                  (fixed Frame) _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q17) _ q6 :); have q25 := (fun
                                                  (q4 : ShelfModel.Sample → Oracle.World) (q5 : Rep q1 w q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ w _ q4 q6 q5 :);
                                                  have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => Frame.Good ρ.1.2 ρ.2) _ _ q7 :); have q19 := (@Transfer.Prog.models_push q1 ((_ : (_ : PUnit.{1}) × Frame) × Oracle.World) (fun ρ =>
                                                  Inv.Palette.Ticket ρ.1.2.toPalette) (Tickets z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Oracle.World) Oracle.Worlds (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                  (fixed Frame) Transfer.Prog.empty z.f) w) (emptyTicket z) (fun i => ⟨⟨PUnit.unit, q2 i⟩, q4 i⟩) (fun i => Inv.Palette.Ticket.menu (Frame.smallMenu (q2 i))) q7 q18 :);
                                                  have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => Inv.Palette.Holds ρ.1.1.2.extra (ρ.1.1.2.reader.table ρ.1.2) (ρ.1.1.2.reader.fee ρ.1.2) ρ.2) _ _ q19 :); have q21 := (Transfer.tr_iff
                                                  (Good z w) (Done z (emptyTicket z) w) _ _ q8 q20 :); have q23 := (fun (q22 : ShelfModel.Sample) => q0 (q2 q22) (q4 q22) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q21 q23) :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Oracle.World) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q27 :)
                                                exact Transfer.doneClose _ _ q29); clear w; intro capture w); rfl

theorem needs_empty : z.Needs z.emptyTicket := by (suffices q0 : ∀ (capture : Frame), Requested capture.book (Inv.Palette.Ticket.menu (Frame.smallMenu capture)) from (by
                                                      set_option backward.isDefEq.respectTransparency false in
                                                      have q13 := fun (q5 : ShelfModel.Stage) => have q11 := (fun (q6 : ShelfModel.Sample → Frame) (q7 : Rep q5 z.f q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                        (fixed Frame) _ z.f _ q6 (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Inv.Palette.Ticket ρ.2.toPalette) _ _ q8 :);
                                                        have q10 := (@Transfer.Prog.fits q5 ((_ : PUnit.{1}) × Frame) (fun ρ => Inv.Palette.Ticket ρ.2.toPalette) (fun ρ => Inv.Palette.Ticket.menu (Frame.smallMenu ρ.2))
                                                        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Tickets z) (fun i => ⟨PUnit.unit, q6 i⟩) q8 q9 :); (Transfer.doneBase q5 _ q10 :) :);
                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 (Type 2) Frame) q11 :)
                                                      have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                        (fixed Frame) _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q4 :);
                                                        have q15 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Frame) (fun ρ => Inv.Palette.Ticket ρ.2.toPalette) (Tickets z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                        (fixed Frame) Transfer.Prog.empty z.f) (emptyTicket z) (fun i => ⟨PUnit.unit, q2 i⟩) (fun i => Inv.Palette.Ticket.menu (Frame.smallMenu (q2 i))) q4 q14 :);
                                                        have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => Requested ρ.1.2.book ρ.2) _ _ q15 :); have q18 := (Transfer.finish (Needs z (emptyTicket z)) _ q16 (fun (q17 : ShelfModel.Sample) =>
                                                        q0 (q2 q17)) :); (Transfer.doneBase q1 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q19 :)
                                                      exact Transfer.doneClose _ _ q21); intro capture); trivial

variable (ω : Oracle.Eye)

theorem honored {t} (ht : z.Needs t) :
    ∃ s, Oracle.Fits s ∧ ∀ w, Oracle.Good s w → z.Done t w := by
  obtain ⟨x,h⟩ : ∃ x : Hy Oracle.Ticket,
      ∀ w, Oracle.Good ((Transfer.Prog.read ((_ : PUnit.{1}) × Oracle.Ticket) (fun ρ => Finset Oracle.Ticket) (fun ρ => {(delta% ρ.2)}) (Transfer.Prog.push PUnit.{1} (fun ρ => Oracle.Ticket)
        (fixed Oracle.Ticket) Transfer.Prog.empty x) Oracle.Worlds (by
                            (set_option backward.isDefEq.respectTransparency false in
                             have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Oracle.Ticket) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Oracle.Ticket)
                               (fixed Oracle.Ticket) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Finset Oracle.Ticket) (fun ρ => {ρ.2}) _ Oracle.Worlds _ q4
                               (@Transfer.tr_std q1 Type Oracle.World) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Oracle.Ticket) q6 :)
                             exact Transfer.doneClose _ _ q8)))) w → z.Done t w := by
    (suffices q0 : ∀ (F : Frame), ∀ (capture : ℝ), capture ≤ Nat.cast F.s.M → ∀ {t : Inv.Palette.Ticket F.toPalette}, Requested F.book t → ∃ x, ∀ (w : Oracle.World), Nat.cast (Finset.card w) ≤ capture ∧ {x} ⊆ w → Inv.Palette.Holds F.extra
       (F.reader.table w) (F.reader.fee w) t from (by
        set_option backward.isDefEq.respectTransparency false in
        have q16 := fun (q9 : ShelfModel.Stage) => have q14 := (fun (q10 : ShelfModel.Sample → Frame) (q11 : Rep q9 z.f q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q10
          (@Transfer.Prog.models_empty q9) q11 :); have q13 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.s.M) _ (fixed ℝ) _ q12 (@Transfer.tr_std q9 Type ℝ) :); (Transfer.doneBase q9 _ q13 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 (Type 2) Frame) q14 :)
        let q19 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f
        have q20 := Transfer.doneClose _ _ q16
        have q87 := fun (q1 : ShelfModel.Stage) => have q85 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q83 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q16) _ q17 :); have q81 := (fun (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q4.stage Oracle.width q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ Oracle.width _ q6
          (@Transfer.Prog.models_empty q4.stage) q7 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.s.M) q19 (fixed ℝ) q20) _ (fun i =>
          Nat.cast (q2 (q4.run i)).s.M) q8 q18 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q21 :); have q79 := (fun (q23 : Reidx q4.stage) (q24 : ∀ (i : ShelfModel.Sample), q6 (q23.run i) ≤ Nat.cast (q2 (q4.run
          (q23.run i))).s.M) => have q77 := (fun (q25 : Reidx q23.stage) (q26 : (i : ShelfModel.Sample) → Inv.Palette.Ticket (q2 (q4.run (q23.run (q25.run i)))).toPalette) (q27 : Rep q25.stage t q26) =>
          have q28 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q23.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q23) q25) :);
          have q29 := (Transfer.Prog.models_push _ (fun ρ => Inv.Palette.Ticket ρ.2.toPalette) (Tickets z) _ t _ q26 q28 q27 :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => Requested ρ.1.2.book ρ.2) _ _ q29 :); have q76 := (fun
          (q31 : Reidx q25.stage) (q32 : ∀ (i : ShelfModel.Sample), Requested (q2 (q4.run (q23.run (q25.run (q31.run i))))).book (q26 (q31.run i))) =>
          have q70 : (∀ (q33 : Hy Oracle.Ticket) (q34 : Reidx q31.stage) (q35 : ShelfModel.Sample → Oracle.Ticket), Rep q34.stage q33 q35 → Transfer.Tr q34.stage (∀ (x : Obj.El Oracle.Worlds), Oracle.Good (Transfer.Prog.read
            ((_ : PUnit.{1}) × Oracle.Ticket) (fun ρ => Finset Oracle.Ticket) (fun ρ => {ρ.2}) (Transfer.Prog.push PUnit.{1} (fun ρ => Oracle.Ticket) (fixed Oracle.Ticket) Transfer.Prog.empty q33) Oracle.Worlds (Transfer.doneClose
            (Transfer.charge ShelfModel.Stage.first (fixed Oracle.Ticket) q33) (Transfer.Prog.Fits ((_ : PUnit.{1}) × Oracle.Ticket) (fun ρ => Finset Oracle.Ticket) (fun ρ => {ρ.2}) (Transfer.Prog.push PUnit.{1} (fun ρ => Oracle.Ticket)
            (fixed Oracle.Ticket) Transfer.Prog.empty q33) Oracle.Worlds) fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × Oracle.Ticket) (fun ρ => Finset Oracle.Ticket) (fun ρ => {ρ.2})
            (Transfer.Prog.push PUnit.{1} (fun ρ => Oracle.Ticket) (fixed Oracle.Ticket) Transfer.Prog.empty q33) Oracle.Worlds) (fixed Oracle.Ticket) q33 Oracle.Ticket (Transfer.tr_std Type Oracle.Ticket) fun y h => Transfer.doneBase j
            (Transfer.Prog.Fits ((_ : PUnit.{1}) × Oracle.Ticket) (fun ρ => Finset Oracle.Ticket) (fun ρ => {ρ.2}) (Transfer.Prog.push PUnit.{1} (fun ρ => Oracle.Ticket) (fixed Oracle.Ticket) Transfer.Prog.empty q33) Oracle.Worlds)
            (Transfer.Prog.fits ((_ : PUnit.{1}) × Oracle.Ticket) (fun ρ => Finset Oracle.Ticket) (fun ρ => {ρ.2}) (Transfer.Prog.push PUnit.{1} (fun ρ => Oracle.Ticket) (fixed Oracle.Ticket) Transfer.Prog.empty q33) Oracle.Worlds (fun i =>
            ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Oracle.Ticket) (fixed Oracle.Ticket) Transfer.Prog.empty q33 (fun i => PUnit.unit) y Transfer.Prog.models_empty h)
            (Transfer.tr_std Type Oracle.World)))) x → Done z t x) fun i => ∀ (y : Finset Oracle.Ticket), Nat.cast (Finset.card y) ≤ q6 (q23.run (q25.run (q31.run (q34.run i)))) ∧ {q35 i} ⊆ y → Inv.Palette.Holds (q2 (q4.run (q23.run
            (q25.run (q31.run (q34.run i)))))).extra ((q2 (q4.run (q23.run (q25.run (q31.run (q34.run i)))))).reader.table y) ((q2 (q4.run (q23.run (q25.run (q31.run (q34.run i)))))).reader.fee y) (q26 (q31.run (q34.run i)))) := (fun
          (q33 : Hy Oracle.Ticket) (q34 : Reidx q31.stage) (q35 : ShelfModel.Sample → Oracle.Ticket) (q36 : Rep q34.stage q33 q35) => have q44 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q23) q25) q31) q34 :); have q54 := (fun
          (q47 : ShelfModel.Stage) => have q52 := (fun (q48 : ShelfModel.Sample → Oracle.Ticket) (q49 : Rep q47 q33 q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Oracle.Ticket) (fixed Oracle.Ticket) _ q33 _ q48
          (@Transfer.Prog.models_empty q47) q49 :); have q51 := (Transfer.Prog.fits _ (fun ρ => Finset Oracle.Ticket) (fun ρ => {ρ.2}) _ Oracle.Worlds _ q50 (@Transfer.tr_std q47 Type Oracle.World) :); (Transfer.doneBase q47 _ q51 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 Type Oracle.Ticket) q52 :) :); let q57 := (Transfer.Prog.push PUnit.{1} (fun ρ => Oracle.Ticket) (fixed Oracle.Ticket) Transfer.Prog.empty q33 :);
          have q58 := (Transfer.doneClose _ _ q54 :); let q59 := (Transfer.Prog.read ((_ : PUnit.{1}) × Oracle.Ticket) (fun ρ => Finset Oracle.Ticket) (fun ρ => {ρ.2}) q57 Oracle.Worlds q58 :); have q68 := (fun (q37 : Obj.El Oracle.Worlds)
          (q38 : Reidx q34.stage) (q39 : ShelfModel.Sample → Oracle.World) (q40 : Rep q38.stage q37 q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Finset Oracle.Ticket) (fixed (Finset Oracle.Ticket)) _ q37 _ q39
          (@Transfer.Prog.models_empty q38.stage) q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@Oracle.Fits._proof_1 Oracle.Ticket q37) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
          (Oracle.rcard q37) _ (fun i => Nat.cast (Finset.card (q39 i))) (@Transfer.Prog.models_empty q38.stage) q42 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ Oracle.width _ (fun i => q6 (q23.run (q25.run
          (q31.run (q34.run (q38.run i)))))) q43 (Rep.reidx q44 q38) :); have q46 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q45 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Oracle.Ticket)
          (fixed Oracle.Ticket) _ q33 _ (fun i => q35 (q38.run i)) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q36 q38) :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _ q55 :);
          have q60 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ q59 _ (fun i => {q35 (q38.run i)}) (@Transfer.Prog.models_empty q38.stage) q56 :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
          Oracle.World) Oracle.Worlds _ q37 _ q39 q60 q40 :); have q62 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ⊆ ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
          (q23.run (q25.run (q31.run (q34.run (q38.run i))))))) (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q4) q23) q25) q31) q34) q38) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ q37 _ q39 q63 q40 :); have q65 := (Transfer.Prog.models_push _ (fun ρ =>
          Inv.Palette.Ticket ρ.1.2.toPalette) (Tickets z) _ t _ (fun i => q26 (q31.run (q34.run (q38.run i)))) q64 (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t q26 q27 q31) q34) q38) :);
          have q66 := (Transfer.Prog.tr_readProp _ (fun ρ => Inv.Palette.Holds ρ.1.1.2.extra (ρ.1.1.2.reader.table ρ.1.2) (ρ.1.1.2.reader.fee ρ.1.2) ρ.2) _ _ q65 :); (Transfer.tr_arrow (Oracle.Good q59 q37) (Done z t q37) _ _
          (Transfer.tr_and _ _ _ _ q46 q62) q66 :) :); (Transfer.tr_all _ _ (fun w => Oracle.Good q59 w → Done z t w) (fun i w => Nat.cast (Finset.card w) ≤ q6 (q23.run (q25.run (q31.run (q34.run i)))) ∧ {q35 i} ⊆ w → Inv.Palette.Holds (q2
          (q4.run (q23.run (q25.run (q31.run (q34.run i)))))).extra ((q2 (q4.run (q23.run (q25.run (q31.run (q34.run i)))))).reader.table w) ((q2 (q4.run (q23.run (q25.run (q31.run (q34.run i)))))).reader.fee w) (q26 (q31.run (q34.run i))))
          (@Transfer.tr_std q34.stage Type Oracle.World) q68 :) :); have q71 := (@Transfer.tr_std q31.stage Type Oracle.Ticket :); have q72 := (@Transfer.tr_ex ((q31.stage : ShelfModel.Stage) :) (((fixed Oracle.Ticket) : Obj) :) (((fun i =>
          Oracle.Ticket) : (ShelfModel.Sample → Type)) :) (((fun x => ∀ (w : Obj.El Oracle.Worlds), Oracle.Good (Transfer.Prog.read ((_ : PUnit.{1}) × Oracle.Ticket) (fun ρ => Finset Oracle.Ticket) (fun ρ => {ρ.2})
          (Transfer.Prog.push PUnit.{1} (fun ρ => Oracle.Ticket) (fixed Oracle.Ticket) Transfer.Prog.empty x) Oracle.Worlds (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first (fixed Oracle.Ticket) x) (Transfer.Prog.Fits
          ((_ : PUnit.{1}) × Oracle.Ticket) (fun ρ => Finset Oracle.Ticket) (fun ρ => {ρ.2}) (Transfer.Prog.push PUnit.{1} (fun ρ => Oracle.Ticket) (fixed Oracle.Ticket) Transfer.Prog.empty x) Oracle.Worlds) fun j =>
          Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × Oracle.Ticket) (fun ρ => Finset Oracle.Ticket) (fun ρ => {ρ.2}) (Transfer.Prog.push PUnit.{1} (fun ρ => Oracle.Ticket)
          (fixed Oracle.Ticket) Transfer.Prog.empty x) Oracle.Worlds) (fixed Oracle.Ticket) x Oracle.Ticket (Transfer.tr_std Type Oracle.Ticket) fun y h => Transfer.doneBase j (Transfer.Prog.Fits ((_ : PUnit.{1}) × Oracle.Ticket) (fun ρ =>
          Finset Oracle.Ticket) (fun ρ => {ρ.2}) (Transfer.Prog.push PUnit.{1} (fun ρ => Oracle.Ticket) (fixed Oracle.Ticket) Transfer.Prog.empty x) Oracle.Worlds) (Transfer.Prog.fits ((_ : PUnit.{1}) × Oracle.Ticket) (fun ρ =>
          Finset Oracle.Ticket) (fun ρ => {ρ.2}) (Transfer.Prog.push PUnit.{1} (fun ρ => Oracle.Ticket) (fixed Oracle.Ticket) Transfer.Prog.empty x) Oracle.Worlds (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ =>
          Oracle.Ticket) (fixed Oracle.Ticket) Transfer.Prog.empty x (fun i => PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std Type Oracle.World)))) w → Done z t w) : (Hy Oracle.Ticket → Prop)) :) (((fun i x =>
          ∀ (w : Oracle.World), Nat.cast (Finset.card w) ≤ q6 (q23.run (q25.run (q31.run i))) ∧ {x} ⊆ w → Inv.Palette.Holds (q2 (q4.run (q23.run (q25.run (q31.run i))))).extra ((q2 (q4.run (q23.run (q25.run (q31.run i))))).reader.table w)
          ((q2 (q4.run (q23.run (q25.run (q31.run i))))).reader.fee w) (q26 (q31.run i))) : (ShelfModel.Sample → Oracle.Ticket → Prop)) :) q71 q70 :); have q74 := (fun (q73 : ShelfModel.Sample) => q0 _ _ (q24 (q25.run (q31.run q73)))
          (q32 q73) :); (Transfer.doneBase q31.stage _ (Transfer.finish _ _ q72 q74) :) :); (Transfer.dischargeProof _ _ _ ht _ q30 q76 :) :); (Transfer.discharge _ _ (Tickets z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q3 q4) q23))) q77 :) :); (Transfer.dischargeProof _ _ _ (width z) _ q22 q79 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q81 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q83 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q85 :)
        exact Transfer.doneClose _ _ q87); clear t ht; intro F capture wb t ht)
    obtain ⟨x,h⟩ := F.reader.honors t ht
    exact ⟨x,fun w hw => h w (by exact_mod_cast hw.1.trans wb) (hw.2 (by simp))⟩
  exact ⟨_,Oracle.fits_singleton x,h⟩

variable {f g : Oracle.Read}

theorem optimistic_on {t} (ht : z.Needs t) (hf : Oracle.Bounded f) :
    ∃ w, z.Done t w ∧ ω.eval f ≤ₐ[z.G.v] f w := by
  obtain ⟨s,hs,g⟩ := z.honored ht
  have : 0 < z.M := by (set_option backward.isDefEq.respectTransparency false in
                        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                        let q6 := Gbig z
                        have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q6 (M z)) (Tropic.fork q4 1 (fun h => M z) fun h => q6) }) 1 (M z) 7 rfl rfl
                        have q9 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q6 (M z))) (Tropic.Op.leSub q4 q6 (M z)) (And.right (@And.right _ _ (@g_size z)))
                        have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q6 (M z)) (Tropic.fork q4 1 (fun h => M z) fun h => q6) }) 0 (Tropic.Op.sub q4 q6 (M z)) 7 rfl rfl
                        have q12 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.radd q4 _ _ _ q10 _ _ q7 q6 _ (@Tropic.spot_intro q4 _ 2 q6 7 rfl rfl) (@Tropic.Op.subRow q4 q6 _))
                        have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.G) q6 (Tropic.Step.one q4)) (@Iff.refl _) (And.left (@And.right _ _ (@g_size z)))
                        have q16 := fun (q13 : Tropic.Good q4 true true q6) => have q15 := (Tropic.Step.sign_zero q4 q6 (@And.left _ _ (@g_size z)) q13 :); (Tropic.Step.cmp_z _ _ _ _ q14 q15 :)
                        have q18 := fun (q1 : ¬0 < M z) => have q5 := (fun (q2 : ¬Tropic.Good q4 true true (M z)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ _) q2) :); have q8 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q7
                          (Classical.byContradiction q5) :); have q11 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q8 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                          (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q10 q9) :); (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q6 (M z)) (Tropic.fork q4 1 (fun h => M z) fun h => q6) }) true q6 true
                                                                           (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                                                           (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))
                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Lin.plus _ _ _ _ _ q12 _ q11) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q16 :)
                        exact Classical.byContradiction q18)
  let c := ω.eval f - z.M⁻¹
  have : ∃ w, z.Done t w ∧ c < f w := by
    by_contra! b
    have u := ω.eval_mono_on z.ready hs hf (Oracle.bounded_const c) (fun w h => by
      rw [iconst_apply]; exact b w (g w h))
    rw [Oracle.Observer.eval_const] at u
    dsimp [c] at u
    exact (sub_lt_self _ (inv_pos.mpr ‹_›)).not_ge u
  obtain ⟨w,h,j⟩ := this
  dsimp [c] at j
  exact ⟨w,h,by (set_option backward.isDefEq.respectTransparency false in
                 let q2 := Scale.v z.G
                 let q3 := ω.eval f
                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                 let q6 := Gbig z
                 let q7 := Tropic.Step.one q5
                 have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q2 q6 q7) (@Iff.refl _) (And.left (@And.right _ _ (@g_size z)))
                 have q11 := fun (q9 : Tropic.Good q5 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q9)
                 let q12 := max (q3 - ieval f w) 0
                 let q13 := Tropic.Step.zero q5
                 let q14 := Tropic.Op.sub q5 q12 q13
                 let q15 : (Tropic.Basis q5) := { base := 21, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q6) fun h => q12)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => M z)
                                                    fun h => (M z)⁻¹) (Tropic.fork q5 5 (fun h => q14) fun h => Tropic.Op.sub q5 q6 (M z)))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q3 - ieval f w) (Tropic.fork q5 8 (fun h =>
                   ieval f w) fun h => q3)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => Tropic.Op.sub q5 q12 (q3 - ieval f w)) fun h => q13) (Tropic.fork q5 12 (fun h => q3 - (M z)⁻¹) fun h => Tropic.Op.sub q5 (ieval f w)
                   (q3 - (M z)⁻¹)))) }
                 have q16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q15 0 q7 21 rfl rfl)
                 have q17 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q2 _ q16) 2
                 have q22 := Tropic.Step.inv_good q5 (M z) ((M z)⁻¹) rfl true true
                 have q23 := Tropic.Step.inv_good q5 (M z) ((M z)⁻¹) rfl false false
                 have q26 := fun (q21 : Tropic.Good q5 false false (M z)) => have q24 := (Tropic.Step.of_zero q5 ((M z)⁻¹) true (Iff.mpr q23 q21) :);
                   (@Iff.mp (0 < M z) (¬Tropic.Good q5 true true (M z)) (Tropic.Op.ltNot q5 q13 (M z)) this (Iff.mp q22 q24) :)
                 have q27 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q15 3 (M z) 21 rfl rfl) _ _ (Tropic.spot_intro q5 q15 4 ((M z)⁻¹) 21 rfl rfl) rfl q26
                 have q28 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q27)
                 let q31 := Tropic.Step.two q5
                 have q33 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q6 (M z))) (Tropic.Op.leSub q5 q6 (M z)) (And.right (@And.right _ _ (@g_size z)))
                 have q34 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro q5 q15 6 _ 21 rfl rfl) q33
                 have q39 := fun (q37 : Tropic.Good q5 true true q6) => have q38 := (Tropic.Step.sign_zero q5 q6 (@And.left _ _ (@g_size z)) q37 :); (Tropic.Step.cmp_z _ _ _ _ q8 q38 :)
                 have q41 := fun (q30 : ¬Tropic.Cmp q5 q31 q6 (M z)) => have q32 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q15 3 (M z) 21 rfl rfl) q30 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 21 3))) q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q15 _ q6 _ (@Tropic.Lin.radd q5 q15 _ _
                   (@Tropic.spot_intro q5 q15 6 _ 21 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 (M z) 21 rfl rfl) q6 _ (Tropic.spot_intro q5 q15 1 q6 21 rfl rfl) (@Tropic.Op.subRow q5 q6 _))) _ q35 :);
                   (Tropic.Lin.finish q5 q15 true q6 true (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.spot_intro q5 q15 1 q6 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot
                      (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) q36 0
                      (@Tropic.checked q5 q15 _ 21 rfl rfl) q39 :)
                 have q42 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 21 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 (M z) 21 rfl rfl) (Classical.byContradiction q41) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q5 q2)
                 have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 7 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 8 _ 21 rfl rfl) q3 _
                   (@Tropic.spot_intro q5 q15 9 q3 21 rfl rfl) (@Tropic.Op.subRow q5 q3 _))) _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 10 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 7 _ 21 rfl rfl) q12 _
                   (Tropic.spot_intro q5 q15 2 q12 21 rfl rfl) (@Tropic.Op.subRow q5 q12 _))
                 have q45 := Tropic.spot_intro q5 q15 12 (q3 - (M z)⁻¹) 21 rfl rfl
                 have q46 := Tropic.Lin.radd _ _ _ _ q45 _ _ (Tropic.spot_intro q5 q15 4 ((M z)⁻¹) 21 rfl rfl) _ _ (Tropic.spot_intro q5 q15 9 q3 21 rfl rfl) (Tropic.Op.subRow q5 q3 ((M z)⁻¹))
                 have q47 := Tropic.Lin.rzPlus _ _ _ q46 _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 13 _ 21 rfl rfl) _ _ q45 _ _ (@Tropic.spot_intro q5 q15 8 _ 21 rfl rfl)
                   (@Tropic.Op.subRow q5 _ _)))
                 have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q14 _ (Tropic.spot_intro q5 q15 5 q14 21 rfl rfl) q13 _ (@Tropic.spot_intro q5 q15 11 q13 21 rfl rfl) q12 _
                   (Tropic.spot_intro q5 q15 2 q12 21 rfl rfl) (@Tropic.Op.subRow q5 q12 q13))) _ q47
                 have q49 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q44 _ q48)
                 have q50 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q13)
                 have q51 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q5 q15 11 q13 21 rfl rfl) q50
                 have q52 := Tropic.Lin.plus _ _ _ _ _ q49 (Tropic.Pack.spot (Nat.pow 21 11)) q51
                 have q54 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q14 _ (Tropic.spot_intro q5 q15 5 q14 21 rfl rfl) q13 _ (Tropic.spot_intro q5 q15 11 q13 21 rfl rfl) q12 _
                   (Tropic.spot_intro q5 q15 2 q12 21 rfl rfl) (@Tropic.Op.subRow q5 q12 q13)))
                 have q55 := Tropic.Lin.ofGood _ _ false q12 false _ _ (Tropic.spot_intro q5 q15 11 q13 21 rfl rfl) rfl
                 have q66 := fun (q64 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 (ieval f w) (q3 - (M z)⁻¹))) => Iff.mp (Tropic.Op.ltNot q5 (q3 - (M z)⁻¹) (ieval f w)) j (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ _)
                   (@Tropic.Step.sign_cover q5 _ q64))
                 have q67 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q5 q15 13 _ 21 rfl rfl) (Classical.byContradiction q66)
                 have q85 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 2)) 1))) 21 rfl rfl
                 have q90 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                   (Tropic.Pack.spot (Nat.pow 21 0)) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))))) 21 rfl rfl
                 have q92 := fun (q1 : ¬AlmostLE q2 q3 (ieval f w)) => have q19 := (fun (q18 : ¬Tropic.Cmp q5 q2 q7 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q18) :); have q20 := (Tropic.Mag.weak _ _ _ _ _ _
                   (Tropic.spot_intro q5 q15 0 q7 21 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q12 21 rfl rfl) (Classical.byContradiction q19) q11 (Tropic.Mag.rootMark q5 q2) :); have q29 := (Tropic.Mag.plus _ _ _ _ q17 _
                   (Tropic.Mag.plus _ _ _ _ q20 _ q28) :); have q58 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q11 :); have q60 := (fun (q53 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q12 (q3 - ieval f w))) =>
                   have q56 := (Tropic.Lin.ofGood _ _ false q12 false _ _ (Tropic.spot_intro q5 q15 5 q14 21 rfl rfl) (Tropic.Op.maxComp q5 (q3 - ieval f w) q13 q53) :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                   (Nat.pow 21 11)) q55 (Tropic.Pack.spot (Nat.pow 21 5)) q56 :); (Tropic.Lin.finish q5 q15 false q12 false (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q5 q15 2 q12 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11))
                   (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Lin.plus _ _ _ _ _ q54 _ q57) 0 (@Tropic.checked q5 q15 _ 21 rfl rfl) q58 :) :); have q61 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q60) :);
                   have q62 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q5 q15 10 _ 21 rfl rfl) q61 :); have q75 := (fun (q70 : Tropic.Good q5 true true q14) => have q71 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxY q5
                   (q3 - ieval f w) q13) q70 :); have q72 := (Tropic.Lin.ofGood _ _ false q12 false _ _ (Tropic.spot_intro q5 q15 5 q14 21 rfl rfl) q71 :); have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 11)) q55
                   (Tropic.Pack.spot (Nat.pow 21 5)) q72 :); (Tropic.Lin.finish q5 q15 false q12 false (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q5 q15 2 q12 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.spot
                   (Nat.pow 21 5)))) (Tropic.Lin.plus _ _ _ _ _ q54 _ q73) 0 (@Tropic.checked q5 q15 _ 21 rfl rfl) q58 :) :); have q77 := (fun (q43 : ¬Tropic.Cmp q5 q31 q14 (M z)⁻¹) => have q63 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                   (Tropic.spot_intro q5 q15 4 ((M z)⁻¹) 21 rfl rfl) q43 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) q63 (Tropic.Pack.spot (Nat.pow 21 13)) q67 :);
                   have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) q62 _ q68 :); (Tropic.Lin.finish q5 q15 true q14 true (Tropic.Pack.spot (Nat.pow 21 5))
                   (Tropic.spot_intro q5 q15 5 q14 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot
                   (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Pack.swap (Tropic.Pack.plus
                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))))))) (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.plus (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.spot (Nat.pow 21 13))))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q69) 0
                   (@Tropic.checked q5 q15 _ 21 rfl rfl) q75 :) :); have q80 := (fun (q78 : Tropic.Good q5 false false q14) => Tropic.Lin.finish q5 q15 false q12 false (Tropic.Pack.spot (Nat.pow 21 2))
                   (Tropic.spot_intro q5 q15 2 q12 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.spot (Nat.pow 21 5)))) (@Tropic.Lin.plus q5 q15 _ q12 _ q54 _ (@Tropic.Lin.plus q5 q15 _ q12 _ q55 _
                   (@Tropic.Lin.ofGood q5 q15 _ q12 _ q14 _ (Tropic.spot_intro q5 q15 5 q14 21 rfl rfl) q78))) 0 (@Tropic.checked q5 q15 _ 21 rfl rfl) q58 :); have q81 := (Tropic.Mag.weak _ _ _ _ _ _
                   (Tropic.spot_intro q5 q15 5 q14 21 rfl rfl) _ _ (Tropic.spot_intro q5 q15 4 ((M z)⁻¹) 21 rfl rfl) (Classical.byContradiction q77) q80 (Tropic.Mag.twoMark q5 q2) :); have q87 := (fun (q82 : ¬Tropic.Cmp q5 q31 q12 q14) =>
                   have q83 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q15 5 q14 21 rfl rfl) q82 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 11)) q55 (Tropic.Pack.spot
                   (Nat.pow 21 5)) q83 :); (Tropic.Lin.finish q5 q15 false q12 false (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q5 q15 2 q12 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.spot (Nat.pow 21 5))))
                   (Tropic.Lin.plus _ _ _ _ _ q54 _ q84) 0 q85 q58 :) :); have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 2 q12 21 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q14 21 rfl rfl)
                   (Classical.byContradiction q87) q58 (Tropic.Mag.twoMark q5 q2) :); have q89 := (Tropic.Mag.plus _ _ _ _ q42 _ (Tropic.Mag.plus _ _ _ _ q81 _ q88) :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _
                   (Tropic.spot_intro q5 q15 0 q7 21 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q6 21 rfl rfl) q8 q11 _ (Tropic.Mag.plus _ _ _ _ q29 _ q89) q90 :); (Tropic.Mag.finish _ _ q91 :)
                 exact Classical.byContradiction q92)⟩

/-- To verify an estimate for evaluations, enough to verify on all scenarios
honoring a given ticket. -/
theorem eval_on {t} (ht : z.Needs t)
    (hf : Oracle.Bounded f) (hg : Oracle.Bounded g)
    (h : ∀ w, z.Done t w → f w ≤ₐ[z.G.v] g w) :
    ω.eval f ≤ₐ[z.G.v] ω.eval g := by
  obtain ⟨w,d,l⟩ := z.optimistic_on ω ht (hf.sub hg)
  rw [Oracle.Observer.eval_sub, Arr.sub_apply] at l
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := ω.eval f - ω.eval g
   let q6 := max q5 0
   let q7 := Tropic.Step.zero q4
   let q8 := Tropic.Op.sub q4 q6 q7
   let q9 := Tropic.Step.one q4
   let q10 := max (ieval f w - ieval g w) 0
   let q11 : (Tropic.Basis q4) := { base := 23, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => max (ω.eval f - ω.eval g - (ieval f w - ieval g w)) 0) (Tropic.fork q4 1 (fun h => q9) fun h => q6)) (Tropic.fork q4 3
                                      (fun h => q8) (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 q6 q5) fun h => q5))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => q7) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 q10
     (ieval f w - ieval g w)) fun h => ieval f w - ieval g w)) (Tropic.fork q4 9 (fun h => q10) (Tropic.fork q4 10 (fun h => ω.eval f - ω.eval g - (ieval f w - ieval g w)) fun h => Tropic.Op.sub q4 (max
     (ω.eval f - ω.eval g - (ieval f w - ieval g w)) 0) (ω.eval f - ω.eval g - (ieval f w - ieval g w))))) }
   have q12 := Tropic.spot_intro q4 q11 4 (Tropic.Op.sub q4 q6 q5) 23 rfl rfl
   have q13 := Tropic.Lin.radd _ _ _ _ q12 _ _ (Tropic.spot_intro q4 q11 5 q5 23 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 q6 23 rfl rfl) (Tropic.Op.subRow q4 q6 q5)
   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 3 q8 23 rfl rfl) _ _ (Tropic.spot_intro q4 q11 6 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 q6 23 rfl rfl) (Tropic.Op.subRow q4 q6 q7)
   have q15 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.rzNeg _ _ _ q14)
   have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 10 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 8 _ 23 rfl rfl) q5 _ (Tropic.spot_intro q4 q11 5 q5 23 rfl rfl) (@Tropic.Op.subRow q4 q5 _)) _
     (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 11 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 10 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 0 _ 23 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 7 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 8 _ 23 rfl rfl) q10 _ (@Tropic.spot_intro q4 q11 9 q10 23 rfl rfl)
     (@Tropic.Op.subRow q4 q10 _))) _ q16
   have q18 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q17)
   have q19 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q7)
   have q20 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q11 6 q7 23 rfl rfl) q19
   let q23 := Tropic.Step.two q4
   have q27 := Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q4 q11 6 q7 23 rfl rfl) rfl
   have q31 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 2)) 1))) 23 rfl rfl
   have q39 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.G) q9 q10) (@Iff.refl _) (h _ d)
   have q47 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q4 q11 7 _ 23 rfl rfl) (Tropic.Op.maxX q4 (ieval f w - ieval g w) q7)
   have q50 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q4 q11 11 _ 23 rfl rfl) (@Tropic.Op.maxX q4 _ q7)
   have q61 := Tropic.spot_intro q4 q11 0 (max (ω.eval f - ω.eval g - (ieval f w - ieval g w)) 0) 23 rfl rfl
   have q62 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.G) q9 (max (ω.eval f - ω.eval g - (ieval f w - ieval g w)) 0)) (@Iff.refl _) l
   have q63 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))))) 23 rfl rfl
   have q65 := fun (q1 : ¬AlmostLE (Scale.v z.G) (ω.eval f) (ω.eval g)) => have q25 := (fun (q24 : ¬Tropic.Cmp q4 (Scale.v z.G) q9 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q24) :); have q26 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q25) (@Tropic.Step.cmp_z q4 _ q9 _ (@Iff.mp _ _ (@Iff.refl _) l)) :); have q33 := (fun (q22 : ¬Tropic.Cmp q4 q23 q6 q8) => have q28 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q4 q11 3 q8 23 rfl rfl) q22 :); have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 6)) q27 (Tropic.Pack.spot (Nat.pow 23 3)) q28 :); have q30 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q4 q11 _ q6 _ (Tropic.Lin.rzNeg _ _ _ q14)) _ q29 :); (Tropic.Lin.finish q4 q11 false q6 false (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q4 q11 2 q6 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot
     (Nat.pow 23 3)))) q30 0 q31 q26 :) :); have q35 := (fun (q21 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q6 q5)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q26 (Tropic.Op.maxComp q4 q5 q7 q21) :);
     have q36 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q35) :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 6)) q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))
     (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q12 q36) :); have q40 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q26 :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q9 23 rfl rfl) _ _
     (Tropic.spot_intro q4 q11 2 q6 23 rfl rfl) (Classical.byContradiction q25) (@Tropic.Step.cmp_z q4 _ q9 _ (@Iff.mp _ _ (@Iff.refl _) l)) (Tropic.Mag.rootMark q4 (Scale.v z.G)) :); have q45 := (fun (q38 : Tropic.Promo q4 true q8 q10) =>
     have q41 := (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.promo_cmp _ _ _ _ q38) q40 :); have q43 := (Tropic.Mag.plus _ _ _ _ q42 _ (@Tropic.Mag.plus q4 q11 _ _ (@Tropic.Mag.weak q4 q11 _ q23 q6 _
     (Tropic.spot_intro q4 q11 2 q6 23 rfl rfl) q8 _ (Tropic.spot_intro q4 q11 3 q8 23 rfl rfl) (Classical.byContradiction q33) q26 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q11 _ q23 q8 _
     (Tropic.spot_intro q4 q11 3 q8 23 rfl rfl) q10 _ (Tropic.spot_intro q4 q11 9 q10 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q38) q40 (@Tropic.Mag.twoMark q4 _))) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q11 9 q10 23 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q9 23 rfl rfl) q39 q41 _ q43 (@Tropic.checked q4 q11 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q44 :) :); have q46 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q4 q11 9 q10 23 rfl rfl) q45 :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q46 (Tropic.Pack.spot (Nat.pow 23 7)) q47 :); have q56 := (fun
     (q53 : Tropic.Good q4 true true q8) => have q54 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q4 q5 q7) q53 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q26 q54 :) :); have q58 := (fun
     (q2 : ¬Tropic.Promo q4 true q8 (max (ω.eval f - ω.eval g - (ieval f w - ieval g w)) 0)) => have q49 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q4 q11 0 _ 23 rfl rfl) q2 :); have q51 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q49 (Tropic.Pack.spot (Nat.pow 23 11)) q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q18 _ q37) _ (Tropic.Lin.plus _ _ _ _ _ q48 _ q51) :);
     (Tropic.Lin.finish q4 q11 true q8 true (Tropic.Pack.spot (Nat.pow 23 3)) (@Tropic.spot_intro q4 _ 3 q8 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot
     (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))
     (Tropic.Pack.spot (Nat.pow 23 11))))) q52 0 (@Tropic.checked q4 q11 _ 23 rfl rfl) q56 :) :); have q59 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q58) :); have q60 := (Tropic.Mag.plus _ _ _ _ q42 _
     (@Tropic.Mag.plus q4 q11 _ _ (@Tropic.Mag.weak q4 q11 _ q23 q6 _ (Tropic.spot_intro q4 q11 2 q6 23 rfl rfl) q8 _ (Tropic.spot_intro q4 q11 3 q8 23 rfl rfl) (Classical.byContradiction q33) q26 (@Tropic.Mag.twoMark q4 _)) _
     (@Tropic.Mag.weak q4 q11 _ q23 q8 _ (Tropic.spot_intro q4 q11 3 q8 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 0 _ 23 rfl rfl) q59 q40 (@Tropic.Mag.twoMark q4 _))) :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ q61 _ _
     (Tropic.spot_intro q4 q11 1 q9 23 rfl rfl) q62 (Tropic.Step.cmp_link _ q23 _ _ q59 q40) _ q60 q63 :); (Tropic.Mag.finish _ _ q64 :)
   exact Classical.byContradiction q65)

theorem eval_mono (hf : Oracle.Bounded f) (hg : Oracle.Bounded g)
    (h : ∀ w, z.Good w → f w ≤ₐ[z.G.v] g w) :
    ω.eval f ≤ₐ[z.G.v] ω.eval g :=
  z.eval_on ω z.needs_empty hf hg fun w d => h w ((z.good_iff w).mpr d)

theorem optimistic (hf : Oracle.Bounded f) :
    ∃ w, z.Good w ∧ ω.eval f ≤ₐ[z.G.v] f w := by
  obtain ⟨w,d,u⟩ := z.optimistic_on ω z.needs_empty hf
  exact ⟨_,(z.good_iff w).mpr d,u⟩

theorem pessimistic (hf : Oracle.Bounded f) :
    ∃ w, z.Good w ∧ f w ≤ₐ[z.G.v] ω.eval f := by
  obtain ⟨w,d,u⟩ := z.optimistic ω hf.neg
  rw [Oracle.Observer.eval_neg,Arr.neg_apply] at u
  exact ⟨_,d,by (set_option backward.isDefEq.respectTransparency false in
                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                 let q5 := ieval f w - ω.eval f
                 let q6 := max q5 0
                 let q7 := Tropic.Step.zero q4
                 let q8 := Tropic.Op.sub q4 q6 q7
                 let q9 : (Tropic.Basis q4) := { base := 27, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => max (-ω.eval f - -ieval f w) 0) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6))
                                                   (Tropic.fork q4 3 (fun h => q8) (Tropic.fork q4 4 (fun h => q5) fun h => ω.eval f))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => ieval f w) (Tropic.fork q4 7 (fun h =>
                   Tropic.Op.sub q4 q6 q5) fun h => q7)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => -ω.eval f) fun h => -ieval f w) (Tropic.fork q4 11 (fun h => -ω.eval f - -ieval f w) fun h => Tropic.Op.sub q4 (max
                   (-ω.eval f - -ieval f w) 0) (-ω.eval f - -ieval f w)))) }
                 have q10 := Tropic.spot_intro q4 q9 7 (Tropic.Op.sub q4 q6 q5) 27 rfl rfl
                 have q11 := Tropic.Lin.radd _ _ _ _ q10 _ _ (Tropic.spot_intro q4 q9 4 q5 27 rfl rfl) _ _ (Tropic.spot_intro q4 q9 2 q6 27 rfl rfl) (Tropic.Op.subRow q4 q6 q5)
                 have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q9 3 q8 27 rfl rfl) _ _ (Tropic.spot_intro q4 q9 8 q7 27 rfl rfl) _ _ (Tropic.spot_intro q4 q9 2 q6 27 rfl rfl) (Tropic.Op.subRow q4 q6 q7)
                 have q13 := Tropic.Lin.rzPlus _ _ _ q11 _ (Tropic.Lin.rzNeg _ _ _ q12)
                 have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ q5 _ (@Tropic.spot_intro q4 _ 4 q5 27 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 5 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 27 rfl rfl)
                   (@Tropic.Op.subRow q4 _ _))) _ q13
                 have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q9 9 (-ω.eval f) 27 rfl rfl) _ _ (Tropic.spot_intro q4 q9 5 (ω.eval f) 27 rfl rfl) _ _ (Tropic.spot_intro q4 q9 8 q7 27 rfl rfl) (Tropic.Op.negRow q4 (ω.eval f))
                 have q16 := Tropic.Lin.rzPlus _ _ _ q15 _ (@Tropic.Lin.rzNeg q4 q9 _ (@Tropic.Lin.radd q4 q9 _ _ (@Tropic.spot_intro q4 q9 10 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q9 6 _ 27 rfl rfl) q7 _
                   (Tropic.spot_intro q4 q9 8 q7 27 rfl rfl) (@Tropic.Op.negRow q4 _)))
                 have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q9 _ _ (@Tropic.spot_intro q4 q9 11 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q9 10 _ 27 rfl rfl) _ _ (Tropic.spot_intro q4 q9 9 (-ω.eval f) 27 rfl rfl)
                   (@Tropic.Op.subRow q4 _ _)) _ (@Tropic.Lin.rzNeg q4 q9 _ (@Tropic.Lin.radd q4 q9 _ _ (@Tropic.spot_intro q4 q9 12 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q9 11 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q9 0 _ 27 rfl rfl)
                   (@Tropic.Op.subRow q4 _ _)))
                 have q18 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
                 have q19 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q7)
                 have q20 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q9 8 q7 27 rfl rfl) q19
                 have q21 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q18) (Tropic.Pack.spot (Nat.pow 27 8)) q20
                 let q24 := Tropic.Step.two q4
                 have q28 := Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q4 q9 8 q7 27 rfl rfl) rfl
                 have q32 := Tropic.checked q4 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 2)) 1))) 27 rfl rfl
                 have q39 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q4 q9 12 _ 27 rfl rfl) (@Tropic.Op.maxX q4 _ q7)
                 have q50 := Tropic.spot_intro q4 q9 1 (Tropic.Step.one q4) 27 rfl rfl
                 have q53 := Tropic.spot_intro q4 q9 0 (max (-ω.eval f - -ieval f w) 0) 27 rfl rfl
                 have q54 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.G) (Tropic.Step.one q4) (max (-ω.eval f - -ieval f w) 0)) (@Iff.refl _) u
                 have q55 := Tropic.checked q4 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 27 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus
                   (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))))) 27 rfl rfl
                 have q57 := fun (q1 : ¬AlmostLE (Scale.v z.G) (ieval f w) (ω.eval f)) => have q26 := (fun (q25 : ¬Tropic.Cmp q4 (Scale.v z.G) (Tropic.Step.one q4) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :);
                   have q27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) (@Tropic.Step.cmp_z q4 _ _ _ (@Iff.mp _ _ (@Iff.refl _) u)) :); have q34 := (fun (q23 : ¬Tropic.Cmp q4 q24 q6 q8) =>
                   have q29 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q9 3 q8 27 rfl rfl) q23 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 8)) q28 (Tropic.Pack.spot (Nat.pow 27 3)) q29 :);
                   have q31 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q9 _ q6 _ (Tropic.Lin.rzNeg _ _ _ q12)) _ q30 :); (Tropic.Lin.finish q4 q9 false q6 false (Tropic.Pack.spot (Nat.pow 27 2))
                   (Tropic.spot_intro q4 q9 2 q6 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 3)))) q31 0 q32 q27 :) :); have q36 := (fun (q22 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q6 q5)) =>
                   Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q27 (Tropic.Op.maxComp q4 q5 q7 q22) :); have q37 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q36) :); have q45 := (fun
                   (q42 : Tropic.Good q4 true true q8) => have q43 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q4 q5 q7) q42 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q27 q43 :) :); have q47 := (fun
                   (q2 : ¬Tropic.Promo q4 true q8 (max (-ω.eval f - -ieval f w) 0)) => have q38 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q4 q9 0 _ 27 rfl rfl) q2 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 27 0))) q38 (Tropic.Pack.spot (Nat.pow 27 12)) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))
                   (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q10 q37) _ q40 :); (Tropic.Lin.finish q4 q9 true q8 true (Tropic.Pack.spot (Nat.pow 27 3)) (@Tropic.spot_intro q4 _ 3 q8 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot
                   (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 27 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))))))
                   (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.spot (Nat.pow 27 12)))))
                   (Tropic.Lin.plus _ _ _ _ _ q21 _ q41) 0 (@Tropic.checked q4 q9 _ 27 rfl rfl) q45 :) :); have q48 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q47) :); have q49 := (Tropic.Step.cmp_link _ _ _ _
                   (Classical.byContradiction q34) q27 :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _ q50 _ _ (Tropic.spot_intro q4 q9 2 q6 27 rfl rfl) (Classical.byContradiction q26) (@Tropic.Step.cmp_z q4 _ _ _ (@Iff.mp _ _
                   (@Iff.refl _) u)) (Tropic.Mag.rootMark q4 (Scale.v z.G)) :); have q52 := (Tropic.Mag.plus _ _ _ _ q51 _ (@Tropic.Mag.plus q4 q9 _ _ (@Tropic.Mag.weak q4 q9 _ q24 q6 _ (Tropic.spot_intro q4 q9 2 q6 27 rfl rfl) q8 _
                   (Tropic.spot_intro q4 q9 3 q8 27 rfl rfl) (Classical.byContradiction q34) q27 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q9 _ q24 q8 _ (Tropic.spot_intro q4 q9 3 q8 27 rfl rfl) _ _
                   (@Tropic.spot_intro q4 q9 0 _ 27 rfl rfl) q48 q49 (@Tropic.Mag.twoMark q4 _))) :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ q53 _ _ q50 q54 (Tropic.Step.cmp_link _ q24 _ _ q48 q49) _ q52 q55 :);
                   (Tropic.Mag.finish _ _ q56 :)
                 exact Classical.byContradiction q57)⟩

theorem eval_le (hf : Oracle.Bounded f) {c}
    (h : ∀ w, z.Good w → f w ≤ₐ[z.G.v] c) :
    ω.eval f ≤ₐ[z.G.v] c := by
  obtain ⟨w,d,u⟩ := z.optimistic ω hf
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := ω.eval f
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := max (q2 - c) 0
   let q7 := Tropic.Step.zero q5
   let q8 := Tropic.Op.sub q5 q6 q7
   let q9 := Tropic.Step.one q5
   let q10 : (Tropic.Basis q5) := { base := 29, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => max (q2 - ieval f w) 0) (Tropic.fork q5 1 (fun h => q9) fun h => q6)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q8)
                                      fun h => q2 - c) (Tropic.fork q5 5 (fun h => c) fun h => q2))) (Tropic.fork q5 10 (Tropic.fork q5 8 (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 q6 (q2 - c)) fun h => q7) (Tropic.fork q5 9 (fun h =>
     ieval f w - c) fun h => ieval f w)) (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h => Tropic.Op.sub q5 (max (ieval f w - c) 0) (ieval f w - c)) fun h => max (ieval f w - c) 0) (Tropic.fork q5 13 (fun h => q2 - ieval f w) fun h =>
     Tropic.Op.sub q5 (max (q2 - ieval f w) 0) (q2 - ieval f w)))) }
   have q11 := Tropic.spot_intro q5 q10 7 (Tropic.Op.sub q5 q6 (q2 - c)) 29 rfl rfl
   have q12 := Tropic.Lin.radd _ _ _ _ q11 _ _ (Tropic.spot_intro q5 q10 4 (q2 - c) 29 rfl rfl) _ _ (Tropic.spot_intro q5 q10 2 q6 29 rfl rfl) (Tropic.Op.subRow q5 q6 (q2 - c))
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q10 3 q8 29 rfl rfl) _ _ (Tropic.spot_intro q5 q10 8 q7 29 rfl rfl) _ _ (Tropic.spot_intro q5 q10 2 q6 29 rfl rfl) (Tropic.Op.subRow q5 q6 q7)
   have q14 := Tropic.Lin.rzPlus _ _ _ q12 _ (Tropic.Lin.rzNeg _ _ _ q13)
   have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 29 rfl rfl) c _ (@Tropic.spot_intro q5 _ 5 c 29 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 6 q2 29 rfl rfl)
     (@Tropic.Op.subRow q5 q2 c))) _ q14
   have q16 := Tropic.spot_intro q5 q10 9 (ieval f w - c) 29 rfl rfl
   have q17 := Tropic.spot_intro q5 q10 10 (ieval f w) 29 rfl rfl
   have q18 := Tropic.Lin.radd _ _ _ _ q16 _ _ (Tropic.spot_intro q5 q10 5 c 29 rfl rfl) _ _ q17 (Tropic.Op.subRow q5 (ieval f w) c)
   have q19 := Tropic.Lin.rzPlus _ _ _ q18 _ (@Tropic.Lin.rzNeg q5 q10 _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 11 _ 29 rfl rfl) _ _ q16 _ _ (@Tropic.spot_intro q5 q10 12 _ 29 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
   have q20 := Tropic.spot_intro q5 q10 13 (q2 - ieval f w) 29 rfl rfl
   have q21 := Tropic.Lin.radd _ _ _ _ q20 _ _ q17 _ _ (Tropic.spot_intro q5 q10 6 q2 29 rfl rfl) (Tropic.Op.subRow q5 q2 (ieval f w))
   have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzNeg q5 q10 _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 14 _ 29 rfl rfl) _ _ q20 _ _ (@Tropic.spot_intro q5 q10 0 _ 29 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
   have q23 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q22)
   have q24 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q7)
   have q25 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q5 q10 8 q7 29 rfl rfl) q24
   let q28 := Tropic.Step.two q5
   have q32 := Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q5 q10 8 q7 29 rfl rfl) rfl
   have q36 := Tropic.checked q5 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 2)) 1))) 29 rfl rfl
   have q44 := Tropic.spot_intro q5 q10 12 (max (ieval f w - c) 0) 29 rfl rfl
   have q46 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.G) q9 (max (ieval f w - c) 0)) (@Iff.refl _) (h _ d)
   have q53 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q5 q10 11 _ 29 rfl rfl) (Tropic.Op.maxX q5 (ieval f w - c) q7)
   have q56 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q5 q10 14 _ 29 rfl rfl) (Tropic.Op.maxX q5 (q2 - ieval f w) q7)
   have q67 := Tropic.spot_intro q5 q10 0 (max (q2 - ieval f w) 0) 29 rfl rfl
   have q68 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.G) q9 (max (q2 - ieval f w) 0)) (@Iff.refl _) u
   have q69 := Tropic.checked q5 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))))) 29 rfl rfl
   have q71 := fun (q1 : ¬AlmostLE (Scale.v z.G) q2 c) => have q30 := (fun (q29 : ¬Tropic.Cmp q5 (Scale.v z.G) q9 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30)
     (@Tropic.Step.cmp_z q5 _ q9 _ (@Iff.mp _ _ (@Iff.refl _) u)) :); have q38 := (fun (q27 : ¬Tropic.Cmp q5 q28 q6 q8) => have q33 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q10 3 q8 29 rfl rfl) q27 :);
     have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) q32 (Tropic.Pack.spot (Nat.pow 29 3)) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q10 _ q6 _ (Tropic.Lin.rzNeg _ _ _ q13)) _ q34 :);
     (Tropic.Lin.finish q5 q10 false q6 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q5 q10 2 q6 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3))
     (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3)))) q35 0 q36 q31 :) :); have q40 := (fun
     (q26 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q6 (q2 - c))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q31 (Tropic.Op.maxComp q5 (q2 - c) q7 q26) :); have q41 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q40) :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q11 q41) :);
     have q43 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q23) _ q42 :); have q47 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q31 :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q10 1 q9 29 rfl rfl) _ _ (Tropic.spot_intro q5 q10 2 q6 29 rfl rfl) (Classical.byContradiction q30) (@Tropic.Step.cmp_z q5 _ q9 _ (@Iff.mp _ _ (@Iff.refl _) u)) (Tropic.Mag.rootMark q5 (Scale.v z.G)) :);
     have q52 := (fun (q45 : Tropic.Promo q5 true q8 (max (ieval f w - c) 0)) => have q48 := (Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.promo_cmp _ _ _ _ q45) q47 :); have q50 := (Tropic.Mag.plus _ _ _ _ q49 _ (@Tropic.Mag.plus q5 q10 _ _
     (@Tropic.Mag.weak q5 q10 _ q28 q6 _ (Tropic.spot_intro q5 q10 2 q6 29 rfl rfl) q8 _ (Tropic.spot_intro q5 q10 3 q8 29 rfl rfl) (Classical.byContradiction q38) q31 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q10 _ q28 q8 _
     (Tropic.spot_intro q5 q10 3 q8 29 rfl rfl) _ _ q44 (Tropic.Step.promo_cmp _ _ _ _ q45) q47 (@Tropic.Mag.twoMark q5 _))) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ q44 _ _ (Tropic.spot_intro q5 q10 1 q9 29 rfl rfl) q46 q48 _ q50
     (@Tropic.checked q5 q10 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q51 :) :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q44 q52) (Tropic.Pack.spot
     (Nat.pow 29 11)) q53 :); have q62 := (fun (q59 : Tropic.Good q5 true true q8) => have q60 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q5 (q2 - c) q7) q59 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q38) q31 q60 :) :); have q64 := (fun (q3 : ¬Tropic.Promo q5 true q8 (max (q2 - ieval f w) 0)) => have q55 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q10 0 _ 29 rfl rfl) q3 :);
     have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) q55 (Tropic.Pack.spot (Nat.pow 29 14)) q56 :); have q58 := (Tropic.Lin.plus _ _ _ _ _ q43 _ (Tropic.Lin.plus _ _ _ _ _ q54 _ q57) :);
     (Tropic.Lin.finish q5 q10 true q8 true (Tropic.Pack.spot (Nat.pow 29 3)) (@Tropic.spot_intro q5 _ 3 q8 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7))
     (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot
     (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.spot (Nat.pow 29 14))))) q58 0
     (@Tropic.checked q5 q10 _ 29 rfl rfl) q62 :) :); have q65 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q64) :); have q66 := (Tropic.Mag.plus _ _ _ _ q49 _ (@Tropic.Mag.plus q5 q10 _ _ (@Tropic.Mag.weak q5 q10 _ q28 q6 _
     (Tropic.spot_intro q5 q10 2 q6 29 rfl rfl) q8 _ (Tropic.spot_intro q5 q10 3 q8 29 rfl rfl) (Classical.byContradiction q38) q31 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q10 _ q28 q8 _
     (Tropic.spot_intro q5 q10 3 q8 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 0 _ 29 rfl rfl) q65 q47 (@Tropic.Mag.twoMark q5 _))) :); have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _ q67 _ _ (Tropic.spot_intro q5 q10 1 q9 29 rfl rfl) q68
     (Tropic.Step.cmp_link _ q28 _ _ q65 q47) _ q66 q69 :); (Tropic.Mag.finish _ _ q70 :)
   exact Classical.byContradiction q71)

theorem le_eval (hf : Oracle.Bounded f) {c}
    (h : ∀ w, z.Good w → c ≤ₐ[z.G.v] f w) :
    c ≤ₐ[z.G.v] ω.eval f := by
  obtain ⟨w,d,u⟩ := z.pessimistic ω hf
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := ω.eval f
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := max (c - q2) 0
   let q7 := Tropic.Step.zero q5
   let q8 := Tropic.Op.sub q5 q6 q7
   let q9 := Tropic.Step.one q5
   let q10 : (Tropic.Basis q5) := { base := 29, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => max (ieval f w - q2) 0) (Tropic.fork q5 1 (fun h => q9) fun h => q6)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q8)
                                      fun h => c - q2) (Tropic.fork q5 5 (fun h => q2) fun h => c))) (Tropic.fork q5 10 (Tropic.fork q5 8 (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 q6 (c - q2)) fun h => q7) (Tropic.fork q5 9 (fun h =>
     c - ieval f w) fun h => ieval f w)) (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h => Tropic.Op.sub q5 (max (c - ieval f w) 0) (c - ieval f w)) fun h => max (c - ieval f w) 0) (Tropic.fork q5 13 (fun h => ieval f w - q2) fun h =>
     Tropic.Op.sub q5 (max (ieval f w - q2) 0) (ieval f w - q2)))) }
   have q11 := Tropic.spot_intro q5 q10 7 (Tropic.Op.sub q5 q6 (c - q2)) 29 rfl rfl
   have q12 := Tropic.Lin.radd _ _ _ _ q11 _ _ (Tropic.spot_intro q5 q10 4 (c - q2) 29 rfl rfl) _ _ (Tropic.spot_intro q5 q10 2 q6 29 rfl rfl) (Tropic.Op.subRow q5 q6 (c - q2))
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q10 3 q8 29 rfl rfl) _ _ (Tropic.spot_intro q5 q10 8 q7 29 rfl rfl) _ _ (Tropic.spot_intro q5 q10 2 q6 29 rfl rfl) (Tropic.Op.subRow q5 q6 q7)
   have q14 := Tropic.Lin.rzPlus _ _ _ q12 _ (Tropic.Lin.rzNeg _ _ _ q13)
   have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 29 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 5 q2 29 rfl rfl) c _ (@Tropic.spot_intro q5 _ 6 c 29 rfl rfl)
     (@Tropic.Op.subRow q5 c q2))) _ q14
   have q16 := Tropic.spot_intro q5 q10 9 (c - ieval f w) 29 rfl rfl
   have q17 := Tropic.spot_intro q5 q10 10 (ieval f w) 29 rfl rfl
   have q18 := Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ (Tropic.spot_intro q5 q10 6 c 29 rfl rfl) (Tropic.Op.subRow q5 c (ieval f w))
   have q19 := Tropic.Lin.rzPlus _ _ _ q18 _ (@Tropic.Lin.rzNeg q5 q10 _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 11 _ 29 rfl rfl) _ _ q16 _ _ (@Tropic.spot_intro q5 q10 12 _ 29 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
   have q20 := Tropic.spot_intro q5 q10 13 (ieval f w - q2) 29 rfl rfl
   have q21 := Tropic.Lin.radd _ _ _ _ q20 _ _ (Tropic.spot_intro q5 q10 5 q2 29 rfl rfl) _ _ q17 (Tropic.Op.subRow q5 (ieval f w) q2)
   have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzNeg q5 q10 _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 14 _ 29 rfl rfl) _ _ q20 _ _ (@Tropic.spot_intro q5 q10 0 _ 29 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
   have q23 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q22)
   have q24 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q7)
   have q25 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q5 q10 8 q7 29 rfl rfl) q24
   let q28 := Tropic.Step.two q5
   have q32 := Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q5 q10 8 q7 29 rfl rfl) rfl
   have q36 := Tropic.checked q5 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 2)) 1))) 29 rfl rfl
   have q44 := Tropic.spot_intro q5 q10 12 (max (c - ieval f w) 0) 29 rfl rfl
   have q46 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.G) q9 (max (c - ieval f w) 0)) (@Iff.refl _) (h _ d)
   have q53 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q5 q10 11 _ 29 rfl rfl) (Tropic.Op.maxX q5 (c - ieval f w) q7)
   have q56 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q5 q10 14 _ 29 rfl rfl) (Tropic.Op.maxX q5 (ieval f w - q2) q7)
   have q67 := Tropic.spot_intro q5 q10 0 (max (ieval f w - q2) 0) 29 rfl rfl
   have q68 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.G) q9 (max (ieval f w - q2) 0)) (@Iff.refl _) u
   have q69 := Tropic.checked q5 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))))) 29 rfl rfl
   have q71 := fun (q1 : ¬AlmostLE (Scale.v z.G) c q2) => have q30 := (fun (q29 : ¬Tropic.Cmp q5 (Scale.v z.G) q9 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30)
     (@Tropic.Step.cmp_z q5 _ q9 _ (@Iff.mp _ _ (@Iff.refl _) u)) :); have q38 := (fun (q27 : ¬Tropic.Cmp q5 q28 q6 q8) => have q33 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q10 3 q8 29 rfl rfl) q27 :);
     have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) q32 (Tropic.Pack.spot (Nat.pow 29 3)) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q10 _ q6 _ (Tropic.Lin.rzNeg _ _ _ q13)) _ q34 :);
     (Tropic.Lin.finish q5 q10 false q6 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q5 q10 2 q6 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3))
     (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3)))) q35 0 q36 q31 :) :); have q40 := (fun
     (q26 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q6 (c - q2))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q31 (Tropic.Op.maxComp q5 (c - q2) q7 q26) :); have q41 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q40) :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q11 q41) :);
     have q43 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q23) _ q42 :); have q47 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q31 :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q10 1 q9 29 rfl rfl) _ _ (Tropic.spot_intro q5 q10 2 q6 29 rfl rfl) (Classical.byContradiction q30) (@Tropic.Step.cmp_z q5 _ q9 _ (@Iff.mp _ _ (@Iff.refl _) u)) (Tropic.Mag.rootMark q5 (Scale.v z.G)) :);
     have q52 := (fun (q45 : Tropic.Promo q5 true q8 (max (c - ieval f w) 0)) => have q48 := (Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.promo_cmp _ _ _ _ q45) q47 :); have q50 := (Tropic.Mag.plus _ _ _ _ q49 _ (@Tropic.Mag.plus q5 q10 _ _
     (@Tropic.Mag.weak q5 q10 _ q28 q6 _ (Tropic.spot_intro q5 q10 2 q6 29 rfl rfl) q8 _ (Tropic.spot_intro q5 q10 3 q8 29 rfl rfl) (Classical.byContradiction q38) q31 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q10 _ q28 q8 _
     (Tropic.spot_intro q5 q10 3 q8 29 rfl rfl) _ _ q44 (Tropic.Step.promo_cmp _ _ _ _ q45) q47 (@Tropic.Mag.twoMark q5 _))) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ q44 _ _ (Tropic.spot_intro q5 q10 1 q9 29 rfl rfl) q46 q48 _ q50
     (@Tropic.checked q5 q10 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q51 :) :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q44 q52) (Tropic.Pack.spot
     (Nat.pow 29 11)) q53 :); have q62 := (fun (q59 : Tropic.Good q5 true true q8) => have q60 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q5 (c - q2) q7) q59 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q38) q31 q60 :) :); have q64 := (fun (q3 : ¬Tropic.Promo q5 true q8 (max (ieval f w - q2) 0)) => have q55 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q10 0 _ 29 rfl rfl) q3 :);
     have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) q55 (Tropic.Pack.spot (Nat.pow 29 14)) q56 :); have q58 := (Tropic.Lin.plus _ _ _ _ _ q43 _ (Tropic.Lin.plus _ _ _ _ _ q54 _ q57) :);
     (Tropic.Lin.finish q5 q10 true q8 true (Tropic.Pack.spot (Nat.pow 29 3)) (@Tropic.spot_intro q5 _ 3 q8 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7))
     (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot
     (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.spot (Nat.pow 29 14))))) q58 0
     (@Tropic.checked q5 q10 _ 29 rfl rfl) q62 :) :); have q65 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q64) :); have q66 := (Tropic.Mag.plus _ _ _ _ q49 _ (@Tropic.Mag.plus q5 q10 _ _ (@Tropic.Mag.weak q5 q10 _ q28 q6 _
     (Tropic.spot_intro q5 q10 2 q6 29 rfl rfl) q8 _ (Tropic.spot_intro q5 q10 3 q8 29 rfl rfl) (Classical.byContradiction q38) q31 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q10 _ q28 q8 _
     (Tropic.spot_intro q5 q10 3 q8 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 0 _ 29 rfl rfl) q65 q47 (@Tropic.Mag.twoMark q5 _))) :); have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _ q67 _ _ (Tropic.spot_intro q5 q10 1 q9 29 rfl rfl) q68
     (Tropic.Step.cmp_link _ q28 _ _ q65 q47) _ q66 q69 :); (Tropic.Mag.finish _ _ q70 :)
   exact Classical.byContradiction q71)
