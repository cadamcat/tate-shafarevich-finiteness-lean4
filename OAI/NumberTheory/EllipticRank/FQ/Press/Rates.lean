-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.FQ.Press.Window
public import OAI.NumberTheory.EllipticRank.FQ.Bounded

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
set_option synthInstance.maxSize 4096

variable {z : Input} (ω : Oracle.Eye)

def Slot.reader (s : Slot z) : Oracle.Read :=
  Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Frame) × Catalog.Slot (Catalog.tokens (delta% ρ.2).C)) (fun ρ => Oracle.World → ℝ) (fun ρ w => Db.rate ((delta% (delta% ρ.1).2).reader.table w) (delta% ρ.2)) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Frame) (fun ρ => Catalog.Slot (Catalog.tokens (delta% ρ.2).C)) (slots z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) s) Oracle.Read (by
      (set_option backward.isDefEq.respectTransparency false in
       have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q13 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Catalog.Slot (Catalog.tokens (q2 (q4.run i)).C))
         (q6 : Rep q4.stage s q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q4.stage)
         (@Transfer.tr_std q4.stage Type Oracle.World) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q7 (@Transfer.tr_std q4.stage Type ℝ) :);
         have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
         (Rep.reidx q3 q4) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Catalog.Slot (Catalog.tokens ρ.2.C)) (slots z) _ s _ q5 q10 q6 :); have q12 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ w => Db.rate
         (ρ.1.2.reader.table w) ρ.2) _ Oracle.Read _ q11 q9 :); (Transfer.doneBase q4.stage _ q12 :) :); (Transfer.discharge _ _ (slots z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
         (@Transfer.Prog.models_empty q1) q3)) q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q15 :)
       exact Transfer.doneClose _ _ q17))

/-- Entropy (price for reading the symbol in isolation). -/
def Slot.rate (s : Slot z) : z.G.R := score z ω s.reader

theorem Slot.bounded (s : Slot z) : Oracle.Bounded s.reader := by
  (suffices q0 : ∀ (F : Frame), ∀ (x4 : Catalog.Slot (Catalog.tokens F.C)), @Exists ℝ (fun (b : ℝ) => ∀ (w : Oracle.World), @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ ((fun w => Db.rate (F.reader.table w) x4) w)) b) from
     (by
      set_option backward.isDefEq.respectTransparency false in
      have q44 := fun (q28 : ShelfModel.Stage) => have q42 := (fun (q29 : ShelfModel.Sample → Frame) (q30 : Rep q28 z.f q29) => have q40 := (fun (q31 : Reidx q28) (q32 : (i : ShelfModel.Sample) → Catalog.Slot (Catalog.tokens (q29
        (q31.run i)).C)) (q33 : Rep q31.stage s q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q31.stage)
        (@Transfer.tr_std q31.stage Type Oracle.World) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q34 (@Transfer.tr_std q31.stage Type ℝ) :);
        have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q29 (q31.run i)) (@Transfer.Prog.models_empty q31.stage)
        (Rep.reidx q30 q31) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Catalog.Slot (Catalog.tokens ρ.2.C)) (slots z) _ s _ q32 q37 q33 :); have q39 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ w => Db.rate
        (ρ.1.2.reader.table w) ρ.2) _ Oracle.Read _ q38 q36 :); (Transfer.doneBase q31.stage _ q39 :) :); (Transfer.discharge _ _ (slots z) _ _ (@Transfer.Prog.rep_readType q28 _ _ _ _ (@Transfer.Prog.models_push q28
        (PUnit.{1}) _ _ _ z.f _ q29 (@Transfer.Prog.models_empty q28) q30)) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type 2) Frame) q42 :)
      have q71 := fun (q1 : ShelfModel.Stage) => have q69 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q67 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q65 := (fun
        (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Catalog.Slot (Catalog.tokens (q2 (q4.run (q6.run i))).C)) (q8 : Rep q6.stage s q7) => have q60 := (fun (q9 : Obj.El (fixed ℝ)) (q10 : Reidx q6.stage)
        (q11 : ShelfModel.Sample → ℝ) (q12 : Rep q10.stage q9 q11) => have q58 : (∀ (q13 : Obj.El Oracle.Worlds) (q14 : Reidx q10.stage) (q15 : ShelfModel.Sample → Oracle.World), Rep q14.stage (α := fun (i : ShelfModel.Sample) =>
                                                                        Oracle.World) q13 q15 → Transfer.Tr q14.stage (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun
                                                                        (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun
                                                                        (ρ : (_ : Unit) × ℝ) => ℝ) (fixed ℝ) (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) (fixed ℝ) Transfer.Prog.empty |ieval (reader s) q13|) q9)) fun
                                                                        (i : ShelfModel.Sample) => LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun
                                                                        (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |Db.rate (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q14.run i))))).C))
                                                                        (Reader.table (E := (q2 (q4.run (q6.run (q10.run (q14.run i))))).extra) (book := (q2 (q4.run (q6.run (q10.run (q14.run i))))).book) (q2 (q4.run (q6.run (q10.run
                                                                        (q14.run i))))).reader (q15 i)) (q7 (q10.run (q14.run i)))|) (q11 (q14.run i)))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun
                                                                        (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |Db.rate (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q10.run (q14.run i))))).C))
                                                                        (Reader.table (E := (q2 (q4.run (q6.run (q10.run (q14.run i))))).extra) (book := (q2 (q4.run (q6.run (q10.run (q14.run i))))).book) (q2 (q4.run (q6.run (q10.run
                                                                        (q14.run i))))).reader (q15 i)) (q7 (q10.run (q14.run i)))|) (q11 (q14.run i))) : ℝ)) := (fun (q13 : Obj.El Oracle.Worlds) (q14 : Reidx q10.stage)
        (q15 : ShelfModel.Sample → Oracle.World) (q16 : Rep q14.stage q13 q15) => let q17 := (ieval (reader s) q13 :); have q18 := (@internal_abs ℝ Real.linearOrder Real.instAddGroup q17 :); have q26 := (fun (q19 : ShelfModel.Stage) =>
        have q24 := (fun (q20 : ShelfModel.Sample → ℝ) (q21 : Rep q19 q17 q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q17 _ q20 (@Transfer.Prog.models_empty q19) q21 :); have q23 := (Transfer.Prog.fits _
        (fun ρ => ℝ) (fun ρ => |ρ.2|) _ (fixed ℝ) _ q22 (@Transfer.tr_std q19 Type ℝ) :); (Transfer.doneBase q19 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type ℝ) q24 :) :);
        have q27 := (@ieval._proof_1 Oracle.Worlds (fixed ℝ) (reader s) q13 :); have q45 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q10) q14 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
        (fun i => q2 (q4.run (q6.run (q10.run (q14.run i))))) (@Transfer.Prog.models_empty q14.stage) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Catalog.Slot (Catalog.tokens ρ.2.C)) (slots z) _ s _ (fun i => q7 (q10.run
        (q14.run i))) q46 (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s q7 q8 q10) q14) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q44) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q14.stage) (@Transfer.tr_std q14.stage Type Oracle.World) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q49 (@Transfer.tr_std q14.stage Type ℝ) :); have q51 := (@Transfer.Prog.models_push q14.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds
        (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (fixed ℝ)) (reader s)
        (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.rate ((q2 (q4.run (q6.run (q10.run (q14.run i))))).reader.table w) (q7 (q10.run (q14.run i)))) q50 q48 :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) Oracle.Worlds _ q13 _ q15 q51 q16 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q17 _ (fun i => Db.rate ((q2 (q4.run (q6.run (q10.run (q14.run i))))).reader.table (q15 i)) (q7 (q10.run (q14.run i))))
        (@Transfer.Prog.models_empty q14.stage) (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q52) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (|q17|) _ (fun i => |Db.rate ((q2 (q4.run (q6.run (q10.run (q14.run i))))).reader.table (q15 i)) (q7 (q10.run (q14.run i)))|) (@Transfer.Prog.models_empty q14.stage) (Transfer.rep_rewrite _ _ _ q18 _ _ q54) :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q9 _ (fun i => q11 (q14.run i)) q55 (Rep.reidx q12 q14) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q56 :) :);
        (@Transfer.tr_all q10.stage Oracle.Worlds (fun i => Oracle.World) (fun w => |ieval (reader s) w| ≤ q9) (fun i w => |Db.rate ((q2 (q4.run (q6.run (q10.run i)))).reader.table w) (q7 (q10.run i))| ≤ q11 i)
        (@Transfer.tr_std q10.stage Type Oracle.World) q58 :) :); have q61 := (Transfer.tr_ex _ _ (fun b => ∀ (w : Obj.El Oracle.Worlds), |ieval (reader s) w| ≤ b) (fun i b => ∀ (w : Oracle.World), |Db.rate ((q2 (q4.run
        (q6.run i))).reader.table w) (q7 i)| ≤ b) (@Transfer.tr_std q6.stage Type ℝ) q60 :); have q63 := (fun (q62 : ShelfModel.Sample) => q0 (q2 (q4.run (q6.run q62))) (q7 q62) :); have q64 := (Transfer.finish (Oracle.Bounded
        (reader s)) _ q61 q63 :); (Transfer.doneBase q6.stage _ q64 :) :); (Transfer.discharge _ _ (slots z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q65 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q69 :)
      exact Transfer.doneClose _ _ q71); clear s; intro F s); exact F.reader.quote_capped _

variable {t : Tok z}

theorem Tok.rate_margin (w) (h : window (.single t.slot) w) :
    0 ≤ t.slot.reader w ∧ t.slot.reader w ≤ t.size := by
  (suffices q0 : ∀ (F : Frame) {t : Catalog.Tok F.C} (w : Oracle.World), Window F (Ctx.single (Catalog.Sym (Catalog.tokens F.C)) (Catalog.Slot.key t)) w → 0 ≤ (fun w => Db.rate (F.reader.table w) (Catalog.Slot.key t)) w ∧ (fun w => Db.rate
     (F.reader.table w) (Catalog.Slot.key t)) w ≤ Shape.vol (Catalog.Tok.shape t) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q21 := @ieval._proof_1 Oracle.Worlds (fixed ℝ) (Slot.reader (slot t)) w
      have q38 := fun (q22 : ShelfModel.Stage) => have q36 := (fun (q23 : ShelfModel.Sample → Frame) (q24 : Rep q22 z.f q23) => have q34 := (fun (q25 : Reidx q22) (q26 : (i : ShelfModel.Sample) → Catalog.Slot (Catalog.tokens (q23
        (q25.run i)).C)) (q27 : Rep q25.stage (slot t) q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q25.stage)
        (@Transfer.tr_std q25.stage Type Oracle.World) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q28 (@Transfer.tr_std q25.stage Type ℝ) :);
        have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q23 (q25.run i)) (@Transfer.Prog.models_empty q25.stage)
        (Rep.reidx q24 q25) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Catalog.Slot (Catalog.tokens ρ.2.C)) (slots z) _ (slot t) _ q26 q31 q27 :); have q33 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ w => Db.rate
        (ρ.1.2.reader.table w) ρ.2) _ Oracle.Read _ q32 q30 :); (Transfer.doneBase q25.stage _ q33 :) :); (Transfer.discharge _ _ (slots z) _ _ (@Transfer.Prog.rep_readType q22 _ _ _ _ (@Transfer.Prog.models_push q22
        (PUnit.{1}) _ _ _ z.f _ q23 (@Transfer.Prog.models_empty q22) q24)) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type 2) Frame) q36 :)
      have q65 := fun (q1 : ShelfModel.Stage) => have q63 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q61 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q59 := (fun
        (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Catalog.Tok (q2 (q4.run (q6.run i))).C) (q8 : Rep q6.stage t q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
        (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@slot._proof_1 z t) _ (@Transfer.Prog.models_push _ _ _ _ _ t _ q7 q11 q8) :);
        have q13 := (@Transfer.Prog.models_push q6.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Catalog.Slot (Catalog.tokens ρ.2.C)) (slots z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (slot t)
        (fun i => ⟨PUnit.unit, q2 (q4.run (q6.run i))⟩) (fun i => Catalog.Slot.key (q7 i)) q11 q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.single._proof_1 z (slot t)) _ q13 :);
        have q15 := (@Transfer.Prog.models_push q6.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f)
        (Stage.single (slot t)) (fun i => ⟨PUnit.unit, q2 (q4.run (q6.run i))⟩) (fun i => Ctx.single (Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run i))).C)) (Catalog.Slot.key (q7 i))) q11 q14 :); have q57 := (fun
        (q9 : ShelfModel.Sample → Oracle.World) (q10 : Rep q6.stage w q9) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ w _ q9 q15 q10 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Window ρ.1.1.2 ρ.1.2 ρ.2) _ _ q16 :); have q56 := (fun (q18 : Reidx q6.stage) (q19 : ∀ (i : ShelfModel.Sample), Window (q2 (q4.run (q6.run (q18.run i)))) (Ctx.single (Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run
        (q18.run i)))).C)) (Catalog.Slot.key (q7 (q18.run i)))) (q9 (q18.run i))) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q18.stage)
        (@Transfer.tr_std q18.stage ℝ 0) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q6) q18) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@slot._proof_1 z t) _ (@Transfer.Prog.models_push _ _ _ _ _ t _ _ q39 (@Rep.reidx _ _ _ t q7 q8 q18)) :);
        have q41 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Catalog.Slot (Catalog.tokens ρ.2.C)) (slots z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (slot t)
        (fun i => ⟨PUnit.unit, q2 (q4.run (q6.run (q18.run i)))⟩) (fun i => Catalog.Slot.key (q7 (q18.run i))) q39 q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q41 :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage Type Oracle.World) :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q43 (@Transfer.tr_std q18.stage Type ℝ) :); have q45 := (@Transfer.Prog.models_push q18.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (fixed ℝ)) (Slot.reader (slot t)) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.rate ((q2 (q4.run (q6.run (q18.run i)))).reader.table w) (Catalog.Slot.key (q7
        (q18.run i)))) q44 q42 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ w _ (fun i => q9 (q18.run i)) q45 (Rep.reidx q10 q18) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (ieval (Slot.reader (slot t)) w) _ (fun i => Db.rate ((q2 (q4.run (q6.run (q18.run i)))).reader.table (q9 (q18.run i))) (Catalog.Slot.key (q7 (q18.run i)))) q20 (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q46) :);
        have q48 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q47 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@size._proof_1 z t) _ (@Transfer.Prog.models_push _ _ _ _ _ t _ _ q39 (@Rep.reidx _ _ _ t q7 q8 q18)) :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval (Slot.reader (slot t)) w) _ (fun i => Db.rate ((q2 (q4.run (q6.run (q18.run i)))).reader.table (q9 (q18.run i))) (Catalog.Slot.key (q7 (q18.run i))))
        (@Transfer.Prog.models_empty q18.stage) (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q46) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (size t) _ (fun i => Shape.vol (Catalog.Tok.shape (q7
        (q18.run i)))) q50 q49 :); have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q51 :); have q54 := (fun (q53 : ShelfModel.Sample) => q0 _ _ (q19 q53) :); have q55 := (Transfer.finish _ _
        (Transfer.tr_and _ _ _ _ q48 q52) q54 :); (Transfer.doneBase q18.stage _ q55 :) :); (Transfer.dischargeProof _ _ _ h _ q17 q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage Type Oracle.World) q57 :) :);
        (Transfer.discharge _ _ (toks z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q59 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q63 :)
      exact Transfer.doneClose _ _ q65); clear t rate_margin w h; intro F t w h)
  constructor
  · let c := Ctx.single F.C.tokens.Sym (.key t)
    let p := F.reader.table w
    have a : p ⟨c, none, 0, 0⟩ = 0 := h.db.zero _
    rw [← a]
    change _ ≤ p ⟨c, none, 0, Test.exact 1 id⟩
    apply (F.reader.blanket w).mono
    rw [add_zero]; exact Test.fst_le
  · rcases h with ⟨m,p,_,u⟩
    apply p.cap
    obtain ⟨s,hs,e⟩ := u ()
    rwa [Catalog.Slot.key.inj e]

theorem Slot.Awake.reads {s : Slot z} (h : s.Awake) :
    Reads z ω s.reader (s.rate ω) := by
  obtain ⟨t,u,rfl⟩ := h
  exact reads_between reads_zero (reads_const u.size) (Slot.bounded _)
    (Stage.sound_single ⟨t,u,rfl⟩).on (fun w hw => by
      simp only [iconst_apply]; exact Tok.rate_margin _ hw)

theorem Tok.Active.awake (h : t.Active) : t.slot.Awake := ⟨_,h,rfl⟩

theorem Tok.Active.rate_nn (h : t.Active) : 0 ≤ t.slot.rate ω :=
  reads_zero.le (h.awake.reads ω) (Stage.sound_single h.awake).on
    fun w hw => by rw [iconst_apply]; exact (Tok.rate_margin _ hw).1

theorem Tok.Active.rate_le (h : t.Active) : t.slot.rate ω ≤ z.G.res t.size :=
  (h.awake.reads ω).le (reads_const h.size) (Stage.sound_single h.awake).on
    fun w hw => by rw [iconst_apply]; exact (Tok.rate_margin _ hw).2

namespace Stage

def rateRead (c : Stage z) : Oracle.Read :=
  Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (fun ρ => Oracle.World → ℝ) (fun ρ w => ∑ i, Db.rate ((delta% (delta% ρ.1).2).reader.table w) ((delta% ρ.2).slot i))
    (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) c) Oracle.Read (by
      (set_option backward.isDefEq.respectTransparency false in
       have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q13 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2
         (q4.run i)).C))) (q6 : Rep q4.stage c q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q4.stage)
         (@Transfer.tr_std q4.stage Type Oracle.World) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q7 (@Transfer.tr_std q4.stage Type ℝ) :);
         have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
         (Rep.reidx q3 q4) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ q5 q10 q6 :); have q12 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ w =>
         ∑ i, Db.rate (ρ.1.2.reader.table w) (ρ.2.slot i)) _ Oracle.Read _ q11 q9 :); (Transfer.doneBase q4.stage _ q12 :) :); (Transfer.discharge _ _ (contexts z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
         (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q15 :)
       exact Transfer.doneClose _ _ q17))

/-- Sum of rates for this context. -/
def rate (c : Stage z) : z.G.R := score z ω c.rateRead

variable {c d : Stage z}

-- dependent instance Scale.sum takes Small
theorem Sound.sum_reads [z.G.Small c.idx] (h : c.Sound) :
    Reads z ω c.rateRead (Scale.sum (fun i => (c.atSlot i).rate ω)) := by
  let r : c.idx ⟶ᵢ Oracle.Read := opack fun i => (c.atSlot i).reader
  rw [show c.rateRead = sumRead r from by (suffices q0 : ∀ (capture : Frame), ∀ {x8 : Ctx (Catalog.Sym (Catalog.tokens capture.C))}, ∀ (x9 : Finite x8.I), @Eq (Oracle.World → ℝ) (fun w => ∑ i, Db.rate (capture.reader.table w) (x8.slot i))
                                             (fun (w : Oracle.World) => @FMeasure.eval x8.I (@FMeasure.count x8.I (@Finset.univ x8.I (@Fintype.ofFinite x8.I (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x8.I⟩, x9⟩)))) (fun i => (fun i w => Db.rate
                                             (capture.reader.table w) (x8.slot i)) i w)) from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              have q30 := fun (q14 : ShelfModel.Stage) => have q28 := (fun (q15 : ShelfModel.Sample → Frame) (q16 : Rep q14 z.f q15) => have q26 := (fun (q17 : Reidx q14) (q18 : (i : ShelfModel.Sample) → Ctx
                                                (Catalog.Sym (Catalog.tokens (q15 (q17.run i)).C))) (q19 : Rep q17.stage c q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _
                                                (fun i => Oracle.World) (@Transfer.Prog.models_empty q17.stage) (@Transfer.tr_std q17.stage Type Oracle.World) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q20 (@Transfer.tr_std q17.stage Type ℝ) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :);
                                                have q23 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q15 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q16 q17) :);
                                                have q24 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ q18 q23 q19 :); have q25 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ)
                                                (fun ρ w => ∑ i, Db.rate (ρ.1.2.reader.table w) (ρ.2.slot i)) _ Oracle.Read _ q24 q22 :); (Transfer.doneBase q17.stage _ q25 :) :); (Transfer.discharge _ _ (contexts z) _ _
                                                (@Transfer.Prog.rep_readType q14 _ _ _ _ (@Transfer.Prog.models_push q14 (PUnit.{1}) _ _ _ z.f _ q15 (@Transfer.Prog.models_empty q14) q16)) q26 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type 2) Frame) q28 :)
                                              have q32 := @instHFiniteIdx z c
                                              have q33 := @Oracle.blend._proof_1 (idx c) (HMeasure.count (HFinset.univ (idx c))) r
                                              have q38 := @HMeasure.count._proof_1 (idx c) (HFinset.univ (idx c))
                                              have q85 := fun (q1 : ShelfModel.Stage) => have q83 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q81 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Ctx
                                                (Catalog.Sym (Catalog.tokens (q2 (q4.run i)).C))) (q6 : Rep q4.stage c q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i))
                                                (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ q5 q7 q6 :);
                                                have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (idx c) _ (fun i => (q5 i).I)
                                                (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q10 :); have q79 := (fun (q12 : Reidx q4.stage)
                                                (q13 : ∀ (i : ShelfModel.Sample), Finite (q5 (q12.run i)).I) => have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q30) _ (@Transfer.Prog.models_push _ _ _ _ _ c _ _
                                                (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q3 q4) q12)) (@Rep.reidx _ _ _ c q5 q6 q12)) :);
                                                have q34 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q4) q12) :);
                                                have q35 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ (fun i => q5 (q12.run i)) q34 (@Rep.reidx _ _ _ c q5 q6 q12) :);
                                                have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (idx c) _ (fun i => (q5
                                                (q12.run i)).I) (@Transfer.Prog.models_empty q12.stage) q36 :); have q39 := (@Transfer.Prog.models_assumeProof q12.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _
                                                (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (idx c)) q32 (fun i => ⟨PUnit.unit, (q5 (q12.run i)).I⟩) q13 q37 :);
                                                have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ q32) _ q39 :); have q41 := (@Transfer.Prog.models_push q12.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset
                                                (idx c)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (idx c)) (HFinset.univ (idx c)) (fun i => ⟨PUnit.unit, (q5 (q12.run i)).I⟩) (fun
                                                (i : ShelfModel.Sample) => @Finset.univ ((q5 (q12.run i)).I) (Fintype.ofFinite (q5 (q12.run i)).I)) q37 q40 :); have q42 := (@Transfer.Prog.models_push q12.stage ((_ : PUnit.{1}) × Type)
                                                (fun ρ => FMeasure ρ.2) (HMeasure (idx c)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (idx c)) (HMeasure.count (HFinset.univ (idx c)))
                                                (fun i => ⟨PUnit.unit, (q5 (q12.run i)).I⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count ((q5 (q12.run i)).I) (@Finset.univ ((q5 (q12.run i)).I) (Fintype.ofFinite (q5 (q12.run i)).I))) q37
                                                (Transfer.Prog.rep_read _ _ _ _ _ q38 _ q41) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World)
                                                (@Transfer.Prog.models_empty q12.stage) (@Transfer.tr_std q12.stage Type Oracle.World) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _
                                                (fun i => ℝ) q43 (@Transfer.tr_std q12.stage Type ℝ) :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q44 :); have q73 := (fun (q46 : Obj.El (idx c))
                                                (q47 : Reidx q12.stage) (q48 : (i : ShelfModel.Sample) → (q5 (q12.run (q47.run i))).I) (q49 : Rep q47.stage q46 q48) => have q66 := (fun (q50 : ShelfModel.Stage) => have q64 := (fun
                                                (q51 : ShelfModel.Sample → Frame) (q52 : Rep q50 z.f q51) => have q62 := (fun (q53 : Reidx q50) (q54 : (i : ShelfModel.Sample) → Catalog.Slot (Catalog.tokens (q51 (q53.run i)).C))
                                                (q55 : Rep q53.stage (atSlot c q46) q54) => have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World)
                                                (@Transfer.Prog.models_empty q53.stage) (@Transfer.tr_std q53.stage Type Oracle.World) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _
                                                (fun i => ℝ) q56 (@Transfer.tr_std q53.stage Type ℝ) :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                (fixed Frame) _ z.f _ (fun i => q51 (q53.run i)) (@Transfer.Prog.models_empty q53.stage) (Rep.reidx q52 q53) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Catalog.Slot
                                                (Catalog.tokens ρ.2.C)) (slots z) _ (atSlot c q46) _ q54 q59 q55 :); have q61 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ w => Db.rate
                                                (ρ.1.2.reader.table w) ρ.2) _ Oracle.Read _ q60 q58 :); (Transfer.doneBase q53.stage _ q61 :) :); (Transfer.discharge _ _ (slots z) _ _ (@Transfer.Prog.rep_readType q50 _ _ _ _
                                                (@Transfer.Prog.models_push q50 (PUnit.{1}) _ _ _ z.f _ q51 (@Transfer.Prog.models_empty q50) q52)) q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50
                                                (Type 2) Frame) q64 :) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q12.run (q47.run i)))) (@Transfer.Prog.models_empty q47.stage)
                                                (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q47) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ (fun i => q5 (q12.run
                                                (q47.run i))) q67 (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q5 q6 q12) q47) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.I) (idx c) _ q46 _ q48 q68 q49 :);
                                                have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@atSlot._proof_1 z c q46) _ q69 :); have q71 := (@Transfer.Prog.models_push q47.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Catalog.Slot
                                                (Catalog.tokens ρ.2.C)) (slots z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (atSlot c q46) (fun i => ⟨PUnit.unit, q2 (q4.run (q12.run
                                                (q47.run i)))⟩) (fun i => (q5 (q12.run (q47.run i))).slot (q48 i)) q67 q70 :); (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q66) _ q71 :) :); have q74 := (opack_rep
                                                (idx c) Oracle.Read (fun i => Slot.reader (atSlot c i)) _ _ (fun i i_1 w => Db.rate ((q2 (q4.run (q12.run i))).reader.table w) ((q5 (q12.run i)).slot i_1)) q36 q45 q73 :);
                                                have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Oracle.World → ℝ) (Arr (idx c) Oracle.Read) _ r _ (fun i i_1 w => Db.rate ((q2 (q4.run (q12.run i))).reader.table w) ((q5
                                                (q12.run i)).slot i_1)) q42 q74 :); have q76 := (Transfer.tr_eq _ _ (rateRead c) (sumRead r) _ _ q31 (Transfer.Prog.rep_read _ _ _ _ _ q33 _ q75) :); have q78 := (Transfer.finish _ _ q76 (fun
                                                (q77 : ShelfModel.Sample) => q0 _ (q13 q77)) :); (Transfer.doneBase q12.stage _ q78 :) :); (Transfer.dischargeProof _ _ _ (id (@instHFiniteIdx z c)) _ (Transfer.tr_fact (IsHFinite
                                                (idx c)) _ q11) q79 :) :); (Transfer.discharge _ _ (contexts z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                                (@Transfer.Prog.models_empty q1) q3)) q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q83 :)
                                              exact Transfer.doneClose _ _ q85); rename_i qc0; clear c sum_reads qc0 h r; intro capture c capture); funext; simp; congr 1; ext; simp]
  refine reads_sum _ fun i => ?_
  rw [show r i = (c.atSlot i).reader from by (suffices q0 : ∀ (capture : Frame) {c : Ctx (Catalog.Sym (Catalog.tokens capture.C))} (i : c.I), (fun i w => Db.rate (capture.reader.table w) (c.slot i)) i = fun w => Db.rate
                                                (capture.reader.table w) (c.slot i) from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 have q69 := fun (q53 : ShelfModel.Stage) => have q67 := (fun (q54 : ShelfModel.Sample → Frame) (q55 : Rep q53 z.f q54) => have q65 := (fun (q56 : Reidx q53)
                                                   (q57 : (i : ShelfModel.Sample) → Catalog.Slot (Catalog.tokens (q54 (q56.run i)).C)) (q58 : Rep q56.stage (atSlot c i) q57) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                   (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q56.stage) (@Transfer.tr_std q56.stage Type Oracle.World) :);
                                                   have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q59 (@Transfer.tr_std q56.stage Type ℝ) :);
                                                   have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q54 (q56.run i))
                                                   (@Transfer.Prog.models_empty q56.stage) (Rep.reidx q55 q56) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Catalog.Slot (Catalog.tokens ρ.2.C)) (slots z) _
                                                   (atSlot c i) _ q57 q62 q58 :); have q64 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ w => Db.rate (ρ.1.2.reader.table w) ρ.2) _ Oracle.Read _ q63 q61 :);
                                                   (Transfer.doneBase q56.stage _ q64 :) :); (Transfer.discharge _ _ (slots z) _ _ (@Transfer.Prog.rep_readType q53 _ _ _ _ (@Transfer.Prog.models_push q53 (PUnit.{1}) _ _ _ z.f _ q54
                                                   (@Transfer.Prog.models_empty q53) q55)) q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53 (Type 2) Frame) q67 :)
                                                 have q83 := fun (q1 : ShelfModel.Stage) => have q81 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q79 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Ctx
                                                   (Catalog.Sym (Catalog.tokens (q2 (q4.run i)).C))) (q6 : Rep q4.stage c q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i))
                                                   (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ q5 q7 q6 :);
                                                   have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q8 :); have q78 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → (q5 (q10.run i)).I)
                                                   (q12 : Rep q10.stage i q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage)
                                                   (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ (fun i => q5 (q10.run i)) q13
                                                   (@Rep.reidx _ _ _ c q5 q6 q10) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                   (GermKit.U.standard Type) _ (idx c) _ (fun i => (q5 (q10.run i)).I) (@Transfer.Prog.models_empty q10.stage) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                   (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std q10.stage Type Oracle.World) :);
                                                   have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q17 (@Transfer.tr_std q10.stage Type ℝ) :);
                                                   have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Read _ (fun i =>
                                                   Oracle.World → ℝ) q16 q19 :); have q48 := (fun (q21 : Obj.El (idx c)) (q22 : Reidx q10.stage) (q23 : (i : ShelfModel.Sample) → (q5 (q10.run (q22.run i))).I) (q24 : Rep q22.stage q21 q23) =>
                                                   have q41 := (fun (q25 : ShelfModel.Stage) => have q39 := (fun (q26 : ShelfModel.Sample → Frame) (q27 : Rep q25 z.f q26) => have q37 := (fun (q28 : Reidx q25)
                                                   (q29 : (i : ShelfModel.Sample) → Catalog.Slot (Catalog.tokens (q26 (q28.run i)).C)) (q30 : Rep q28.stage (atSlot c q21) q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                   (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q28.stage) (@Transfer.tr_std q28.stage Type Oracle.World) :);
                                                   have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q31 (@Transfer.tr_std q28.stage Type ℝ) :);
                                                   have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q26 (q28.run i))
                                                   (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q27 q28) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Catalog.Slot (Catalog.tokens ρ.2.C)) (slots z) _
                                                   (atSlot c q21) _ q29 q34 q30 :); have q36 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ w => Db.rate (ρ.1.2.reader.table w) ρ.2) _ Oracle.Read _ q35 q33 :);
                                                   (Transfer.doneBase q28.stage _ q36 :) :); (Transfer.discharge _ _ (slots z) _ _ (@Transfer.Prog.rep_readType q25 _ _ _ _ (@Transfer.Prog.models_push q25 (PUnit.{1}) _ _ _ z.f _ q26
                                                   (@Transfer.Prog.models_empty q25) q27)) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 (Type 2) Frame) q39 :) :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
                                                   Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q22) :);
                                                   have q43 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ (fun i => q5 (q10.run (q22.run i))) q42 (@Rep.reidx _ _ _ c _
                                                   (@Rep.reidx _ _ _ c q5 q6 q10) q22) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.I) (idx c) _ q21 _ q23 q43 q24 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _
                                                   (@atSlot._proof_1 z c q21) _ q44 :); have q46 := (@Transfer.Prog.models_push q22.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Catalog.Slot (Catalog.tokens ρ.2.C)) (slots z)
                                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (atSlot c q21) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q22.run i)))⟩) (fun i => (q5 (q10.run
                                                   (q22.run i))).slot (q23 i)) q42 q45 :); (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ q46 :) :); have q49 := (opack_rep (idx c) Oracle.Read (fun i => Slot.reader
                                                   (atSlot c i)) _ _ (fun i i_1 w => Db.rate ((q2 (q4.run (q10.run i))).reader.table w) ((q5 (q10.run i)).slot i_1)) q15 q19 q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
                                                   ρ.1.2 → ρ.2) (Arr (idx c) Oracle.Read) _ r _ (fun i i_1 w => Db.rate ((q2 (q4.run (q10.run i))).reader.table w) ((q5 (q10.run i)).slot i_1)) q20 q49 :);
                                                   have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (idx c) _ i _ q11 q50 q12 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (idx c) Oracle.Read r i) _ q51 :);
                                                   have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@atSlot._proof_1 z c i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ q11 q14 q12) :); have q71 := (@Transfer.Prog.models_push q10.stage
                                                   ((_ : PUnit.{1}) × Frame) (fun ρ => Catalog.Slot (Catalog.tokens ρ.2.C)) (slots z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (atSlot c i)
                                                   (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run i))⟩) (fun i => (q5 (q10.run i)).slot (q11 i)) q13 q70 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q69) _ q71 :);
                                                   have q73 := (Transfer.tr_eq _ _ (ieval r i) (Slot.reader (atSlot c i)) _ _ q52 q72 :); have q76 := (fun (q74 : ShelfModel.Sample) => @q0 (q2 (q4.run (q10.run q74))) (q5 (q10.run q74))
                                                   (q11 q74) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q73 q76) :) :); (Transfer.discharge _ _ (idx c) _ _ q9 q78 :) :); (Transfer.discharge _ _ (contexts z) _ _
                                                   (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q79 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q81 :)
                                                 exact Transfer.doneClose _ _ q83); rename_i qc0; clear c sum_reads qc0 h r i; intro capture c i); rfl]
  exact (h.awake i).reads ω

theorem Sound.rate_reads (h : c.Sound) :
    Reads z ω c.rateRead (c.rate ω) := by
  have := h.small
  have r := h.sum_reads ω
  rwa [← r.score_eq] at r

theorem Sound.rate_prod (hc : c.Sound) (hd : d.Sound) :
    (c.prod d).rate ω = c.rate ω + d.rate ω := by
  refine ((hc.prod hd).rate_reads ω).eq ((hc.rate_reads ω).add (hd.rate_reads ω)) on_true ?_
  (suffices q0 : ∀ (capture : Frame) {c d : Ctx (Catalog.Sym (Catalog.tokens capture.C))} (w : Oracle.World), True → (fun w => ∑ i, Db.rate (capture.reader.table w) ((Ctx.prod c d).slot i)) w = ((fun w => ∑ i, Db.rate
     (capture.reader.table w) (c.slot i)) + fun w => ∑ i, Db.rate (capture.reader.table w) (d.slot i)) w from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := contexts z
      have q32 := fun (q16 : ShelfModel.Stage) => have q30 := (fun (q17 : ShelfModel.Sample → Frame) (q18 : Rep q16 z.f q17) => have q28 := (fun (q19 : Reidx q16) (q20 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q17
        (q19.run i)).C))) (q21 : Rep q19.stage (Stage.prod c d) q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q19.stage)
        (@Transfer.tr_std q19.stage Type Oracle.World) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q22 (@Transfer.tr_std q19.stage Type ℝ) :);
        have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q17 (q19.run i)) (@Transfer.Prog.models_empty q19.stage)
        (Rep.reidx q18 q19) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ (Stage.prod c d) _ q20 q25 q21 :); have q27 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ w =>
        ∑ i, Db.rate (ρ.1.2.reader.table w) (ρ.2.slot i)) _ Oracle.Read _ q26 q24 :); (Transfer.doneBase q19.stage _ q27 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q16 _ _ _ _ (@Transfer.Prog.models_push q16
        (PUnit.{1}) _ _ _ z.f _ q17 (@Transfer.Prog.models_empty q16) q18)) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type 2) Frame) q30 :)
      let q39 := Arr Oracle.Worlds (fixed ℝ)
      let q44 := rateRead c + rateRead d
      have q45 := @instAddElArrFixed._proof_1 Oracle.Worlds ℝ Real.instAdd (rateRead c) (rateRead d)
      have q62 := fun (q46 : ShelfModel.Stage) => have q60 := (fun (q47 : ShelfModel.Sample → Frame) (q48 : Rep q46 z.f q47) => have q58 := (fun (q49 : Reidx q46) (q50 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q47
        (q49.run i)).C))) (q51 : Rep q49.stage c q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q49.stage)
        (@Transfer.tr_std q49.stage Type Oracle.World) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q52 (@Transfer.tr_std q49.stage Type ℝ) :);
        have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q47 (q49.run i)) (@Transfer.Prog.models_empty q49.stage)
        (Rep.reidx q48 q49) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ c _ q50 q55 q51 :); have q57 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ w => ∑ i, Db.rate
        (ρ.1.2.reader.table w) (ρ.2.slot i)) _ Oracle.Read _ q56 q54 :); (Transfer.doneBase q49.stage _ q57 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q46 _ _ _ _ (@Transfer.Prog.models_push q46
        (PUnit.{1}) _ _ _ z.f _ q47 (@Transfer.Prog.models_empty q46) q48)) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 (Type 2) Frame) q60 :)
      have q81 := fun (q65 : ShelfModel.Stage) => have q79 := (fun (q66 : ShelfModel.Sample → Frame) (q67 : Rep q65 z.f q66) => have q77 := (fun (q68 : Reidx q65) (q69 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q66
        (q68.run i)).C))) (q70 : Rep q68.stage d q69) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q68.stage)
        (@Transfer.tr_std q68.stage Type Oracle.World) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q71 (@Transfer.tr_std q68.stage Type ℝ) :);
        have q73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q66 (q68.run i)) (@Transfer.Prog.models_empty q68.stage)
        (Rep.reidx q67 q68) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ d _ q69 q74 q70 :); have q76 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ w => ∑ i, Db.rate
        (ρ.1.2.reader.table w) (ρ.2.slot i)) _ Oracle.Read _ q75 q73 :); (Transfer.doneBase q68.stage _ q76 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q65 _ _ _ _ (@Transfer.Prog.models_push q65
        (PUnit.{1}) _ _ _ z.f _ q66 (@Transfer.Prog.models_empty q65) q67)) q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65 (Type 2) Frame) q79 :)
      have q101 := fun (q1 : ShelfModel.Stage) => have q99 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q97 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2
        (q4.run i)).C))) (q6 : Rep q4.stage c q5) => have q95 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run i))).C))) (q10 : Rep q8.stage d q9) => have q89 := (fun
        (q11 : Obj.El Oracle.Worlds) (q12 : Reidx q8.stage) (q13 : ShelfModel.Sample → Oracle.World) (q14 : Rep q12.stage q11 q13) => have q15 := (@ieval._proof_1 Oracle.Worlds (fixed ℝ) (rateRead (Stage.prod c d)) q11 :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q12) :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ c _ (fun i => q5 (q8.run (q12.run i))) q33 (@Rep.reidx _ q7 _ c _ (@Rep.reidx _ q7 _ c q5 q6 q8) q12) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 _ d _ (fun i => q9 (q12.run i)) q34 (Rep.reidx q10 q12) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _
        (@prod._proof_1 z c d) _ q35 :); have q37 := (@Transfer.Prog.models_push q12.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
        (fixed Frame) Transfer.Prog.empty z.f) (Stage.prod c d) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q12.run i)))⟩) (fun i => Ctx.prod (q5 (q8.run (q12.run i))) (q9 (q12.run i))) q33 q36 :);
        have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ q37 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World)
        (@Transfer.Prog.models_empty q12.stage) (@Transfer.tr_std q12.stage Type Oracle.World) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q40
        (@Transfer.tr_std q12.stage Type ℝ) :); have q42 := (@Transfer.Prog.models_push q12.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q39 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (fixed ℝ)) (rateRead (Stage.prod c d)) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w =>
        ∑ i_1, Db.rate ((q2 (q4.run (q8.run (q12.run i)))).reader.table w) ((Ctx.prod (q5 (q8.run (q12.run i))) (q9 (q12.run i))).slot i_1)) q41 q38 :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) Oracle.Worlds _ q11 _ q13 q42 q14 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ q34 :); have q64 := (@Transfer.Prog.models_push q12.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) q39
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (rateRead c) (fun i => ⟨PUnit.unit, Oracle.World⟩) (fun i w => ∑ i_1, Db.rate ((q2 (q4.run (q8.run
        (q12.run i)))).reader.table w) ((q5 (q8.run (q12.run i))).slot i_1)) q40 q63 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q81) _ (@Transfer.Prog.models_push _ _ _ q7 _ d _ _ q33 (Rep.reidx q10 q12)) :);
        have q83 := (@Transfer.Prog.models_push q12.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => ρ.1.2 → ℝ) q39 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) q39 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (rateRead c)) (rateRead d) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, fun w => ∑ i_1, Db.rate ((q2 (q4.run (q8.run (q12.run i)))).reader.table w) ((q5 (q8.run
        (q12.run i))).slot i_1)⟩) (fun i w => ∑ i_1, Db.rate ((q2 (q4.run (q8.run (q12.run i)))).reader.table w) ((q9 (q12.run i)).slot i_1)) q64 q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q39 _ q44 _ (fun i =>
        (fun w => ∑ i_1, Db.rate ((q2 (q4.run (q8.run (q12.run i)))).reader.table w) ((q5 (q8.run (q12.run i))).slot i_1)) + fun w => ∑ i_1, Db.rate ((q2 (q4.run (q8.run (q12.run i)))).reader.table w) ((q9 (q12.run i)).slot i_1)) q41
        (Transfer.Prog.rep_read _ _ _ _ _ q45 _ q83) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q11 _ q13 q84 q14 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds
        (fixed ℝ) q44 q11) _ q85 :); have q87 := (Transfer.tr_eq _ _ (ieval (rateRead (Stage.prod c d)) q11) (ieval q44 q11) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q43) q86 :); (Transfer.tr_arrow _ _ _ _
        (@Transfer.tr_const q12.stage True) q87 :) :); have q90 := (@Transfer.tr_all q8.stage Oracle.Worlds (fun i => Oracle.World) (fun w => True → ieval (rateRead (Stage.prod c d)) w = ieval q44 w) (fun i w => True → ∑ i_1, Db.rate ((q2
        (q4.run (q8.run i))).reader.table w) ((Ctx.prod (q5 (q8.run i)) (q9 i)).slot i_1) = ((fun w => ∑ i_1, Db.rate ((q2 (q4.run (q8.run i))).reader.table w) ((q5 (q8.run i)).slot i_1)) + fun w => ∑ i_1, Db.rate ((q2 (q4.run
        (q8.run i))).reader.table w) ((q9 i).slot i_1)) w) (@Transfer.tr_std q8.stage Type Oracle.World) q89 :); have q93 := (fun (q91 : ShelfModel.Sample) => @q0 (q2 (q4.run (q8.run q91))) (q5 (q8.run q91)) (q9 q91) :);
        (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q90 q93) :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q95 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q97 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q99 :)
      exact Transfer.doneClose _ _ q101); clear c d rate_prod hc hd; intro capture c d); simp [Ctx.prod, Fintype.sum_sum_type]

theorem Sound.rate_pi {I : Obj.{0}} [HFinite I] [z.G.Small I]
    {c : I ⟶ᵢ contexts z} (h : ∀ i, Sound (c i)) :
    (Stage.pi c).rate ω = Scale.sum (fun i => rate ω (c i)) := by
  let r := opack fun i => rateRead (c i)
  have hr i : Reads z ω (r i) (rate ω (c i)) := by
    rw [show r i = rateRead (c i) from by (suffices q0 : ∀ {I : Type} (capture : Frame) {c : I → Ctx (Catalog.Sym (Catalog.tokens capture.C))} (i : I), (fun i w => ∑ i_1, Db.rate (capture.reader.table w) ((c i).slot i_1)) i = fun w =>
                                             ∑ i_1, Db.rate (capture.reader.table w) ((c i).slot i_1) from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              let q7 := contexts z
                                              have q73 := fun (q57 : ShelfModel.Stage) => have q71 := (fun (q58 : ShelfModel.Sample → Frame) (q59 : Rep q57 z.f q58) => have q69 := (fun (q60 : Reidx q57) (q61 : (i : ShelfModel.Sample) → Ctx
                                                (Catalog.Sym (Catalog.tokens (q58 (q60.run i)).C))) (q62 : Rep q60.stage (ieval c i) q61) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q60.stage) (@Transfer.tr_std q60.stage Type Oracle.World) :);
                                                have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q63 (@Transfer.tr_std q60.stage Type ℝ) :);
                                                have q65 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q58 (q60.run i))
                                                (@Transfer.Prog.models_empty q60.stage) (Rep.reidx q59 q60) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ (ieval c i) _ q61 q66 q62 :);
                                                have q68 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ w => ∑ i, Db.rate (ρ.1.2.reader.table w) (ρ.2.slot i)) _ Oracle.Read _ q67 q65 :);
                                                (Transfer.doneBase q60.stage _ q68 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q57 _ _ _ _ (@Transfer.Prog.models_push q57 (PUnit.{1}) _ _ _ z.f _ q58
                                                (@Transfer.Prog.models_empty q57) q59)) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q57 (Type 2) Frame) q71 :)
                                              have q93 := fun (q1 : ShelfModel.Stage) => have q91 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                (GermKit.U.standard Type) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q89 := (fun (q4 : ShelfModel.Sample → Frame) (q5 : Rep q1 z.f q4) => have q8 := (Transfer.Prog.models_push _
                                                (fun ρ => Frame) (fixed Frame) _ z.f _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q8 :);
                                                have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q7 _ (fun i => Ctx (Catalog.Sym (Catalog.tokens (q4 i).C))) q6 q9 :);
                                                have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q88 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → q2 (q12.run i) → Ctx (Catalog.Sym
                                                (Catalog.tokens (q4 (q12.run i)).C))) (q14 : Rep q12.stage c q13) => have q86 := (fun (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → q2 (q12.run (q15.run i)))
                                                (q17 : Rep q15.stage i q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q12.run (q15.run i)))
                                                (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q12) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i =>
                                                Oracle.World) (@Transfer.Prog.models_empty q15.stage) (@Transfer.tr_std q15.stage Type Oracle.World) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                (fixed ℝ) _ (fun i => ℝ) q19 (@Transfer.tr_std q15.stage Type ℝ) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _
                                                (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Read _ (fun i => Oracle.World → ℝ) q18 q21 :); have q52 := (fun (q23 : Obj.El I) (q24 : Reidx q15.stage) (q25 : (i : ShelfModel.Sample) → q2
                                                (q12.run (q15.run (q24.run i)))) (q26 : Rep q24.stage q23 q25) => have q43 := (fun (q27 : ShelfModel.Stage) => have q41 := (fun (q28 : ShelfModel.Sample → Frame) (q29 : Rep q27 z.f q28) =>
                                                have q39 := (fun (q30 : Reidx q27) (q31 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q28 (q30.run i)).C))) (q32 : Rep q30.stage (ieval c q23) q31) =>
                                                have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q30.stage)
                                                (@Transfer.tr_std q30.stage Type Oracle.World) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q33
                                                (@Transfer.tr_std q30.stage Type ℝ) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                (fixed Frame) _ z.f _ (fun i => q28 (q30.run i)) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx q29 q30) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
                                                (Catalog.tokens ρ.2.C))) q7 _ (ieval c q23) _ q31 q36 q32 :); have q38 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ w => ∑ i, Db.rate (ρ.1.2.reader.table w)
                                                (ρ.2.slot i)) _ Oracle.Read _ q37 q35 :); (Transfer.doneBase q30.stage _ q38 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q27 _ _ _ _ (@Transfer.Prog.models_push q27
                                                (PUnit.{1}) _ _ _ z.f _ q28 (@Transfer.Prog.models_empty q27) q29)) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 (Type 2) Frame) q41 :) :);
                                                have q44 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q4 (q12.run (q15.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx
                                                (Rep.reidx q5 q12) q15) q24) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q12.run (q15.run (q24.run i))))
                                                (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q15) q24) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q7 _
                                                (fun i => Ctx (Catalog.Sym (Catalog.tokens (q4 (q12.run (q15.run (q24.run i)))).C))) q45 (@Transfer.Prog.rep_readType _ _ _ _ _ q44) :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
                                                ρ.1.2 → ρ.2) (Arr I q7) _ c _ (fun i => q13 (q15.run (q24.run i))) q46 (Rep.reidx (@Rep.reidx _ _ _ c q13 q14 q15) q24) :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
                                                ρ.1.1.2) I _ q23 _ q25 q47 q26 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q7 c q23) _ q48 :); have q50 := (@Transfer.Prog.models_push q24.stage
                                                ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (ieval c q23) (fun i =>
                                                ⟨PUnit.unit, q4 (q12.run (q15.run (q24.run i)))⟩) (fun i => q13 (q15.run (q24.run i)) (q25 i)) q44 q49 :); (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q43) _ q50 :) :);
                                                have q53 := (opack_rep _ Oracle.Read (fun i => rateRead (ieval c i)) _ _ (fun i i_1 w => ∑ i_2, Db.rate ((q4 (q12.run (q15.run i))).reader.table w) ((q13 (q15.run i) i_1).slot i_2)) (Rep.reidx
                                                (Rep.reidx q3 q12) q15) q21 q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I Oracle.Read) _ r _ (fun i i_1 w => ∑ i_2, Db.rate ((q4 (q12.run
                                                (q15.run i))).reader.table w) ((q13 (q15.run i) i_1).slot i_2)) q22 q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q16 q54 q17 :);
                                                have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Oracle.Read r i) _ q55 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q4
                                                (q12.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q5 q12) q15) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard
                                                (Type 1)) _ q7 _ (fun i => Ctx (Catalog.Sym (Catalog.tokens (q4 (q12.run (q15.run i))).C))) q18 (@Transfer.Prog.rep_readType _ _ _ _ _ q74) :); have q76 := (Transfer.Prog.models_push _
                                                (fun ρ => ρ.1.2 → ρ.2) (Arr I q7) _ c _ (fun i => q13 (q15.run i)) q75 (Rep.reidx q14 q15) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q16 q76 q17 :);
                                                have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q7 c i) _ q77 :); have q79 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
                                                (Catalog.tokens ρ.2.C))) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (ieval c i) (fun i => ⟨PUnit.unit, q4 (q12.run (q15.run i))⟩) (fun i => q13
                                                (q15.run i) (q16 i)) q74 q78 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q73) _ q79 :); have q81 := (Transfer.tr_eq _ _ (ieval r i) (rateRead
                                                (ieval c i)) _ _ q56 q80 :); have q84 := (fun (q82 : ShelfModel.Sample) => @q0 (q2 (q12.run (q15.run q82))) (q4 (q12.run (q15.run q82))) (q13 (q15.run q82)) (q16 q82) :);
                                                (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q81 q84) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q12) q86 :) :); (Transfer.discharge _ _ (Arr I q7) _ _ q11 q88 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q91 :)
                                              exact Transfer.doneClose _ _ q93); rename_i qc1 qc0; clear I qc1 qc0 c h r i; intro I capture c i); rfl]
    exact (h i).rate_reads ω
  refine ((Sound.pi h).rate_reads ω).eq (reads_sum r hr) on_true ?_
  (suffices q0 : ∀ (capture : Frame), ∀ {x11 : Type}, ∀ [x12 : Finite x11], ∀ {x13 : x11 → Ctx (Catalog.Sym (Catalog.tokens capture.C))}, ∀ (w : Oracle.World), True → @Eq ℝ ((fun (w : Oracle.World) => ∑ i : @SlotList.I
     (@Catalog.Slot capture.g (@Catalog.tokens capture.g capture.C)) (@Ctx.toSlotList (@Catalog.Slot capture.g (@Catalog.tokens capture.g capture.C)) (@Catalog.Sym capture.g (@Catalog.tokens capture.g capture.C)) (@Ctx.pi
     (@Catalog.Slot capture.g (@Catalog.tokens capture.g capture.C)) (@Catalog.Sym capture.g (@Catalog.tokens capture.g capture.C)) x11 (@Fintype.ofFinite x11 (pi._proof_1 (@Sigma.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun
     (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Type) => Finite ρ.2)
     (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun
     (ρ : PUnit.{1}) => Frame) => Type) => Finite ρ.2) => ρ.1.2 → @Ctx (@Catalog.Slot ρ.1.1.2.g (@Catalog.tokens ρ.1.1.2.g ρ.1.1.2.C)) (@Catalog.Sym ρ.1.1.2.g (@Catalog.tokens ρ.1.1.2.g ρ.1.1.2.C))) (@Subtype.mk (@Sigma
     (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Type) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
     Frame) => Type) => Finite ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Type) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
     Frame) PUnit.unit capture) x11) x12) x13))) x13)), @Db.rate (@Catalog.Slot capture.g (@Catalog.tokens capture.g capture.C)) (@Catalog.Sym capture.g (@Catalog.tokens capture.g capture.C)) capture.K
     (@Reader.table capture.toPalette capture.extra capture.book capture.reader w) (@SlotList.slot (@Catalog.Slot capture.g (@Catalog.tokens capture.g capture.C)) (@Ctx.toSlotList (@Catalog.Slot capture.g
     (@Catalog.tokens capture.g capture.C)) (@Catalog.Sym capture.g (@Catalog.tokens capture.g capture.C)) (@Ctx.pi (@Catalog.Slot capture.g (@Catalog.tokens capture.g capture.C)) (@Catalog.Sym capture.g
     (@Catalog.tokens capture.g capture.C)) x11 (@Fintype.ofFinite x11 (pi._proof_1 (@Sigma.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Type) fun
     (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Type) => Finite ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun
     (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Type) => Finite ρ.2) => ρ.1.2 → @Ctx
     (@Catalog.Slot ρ.1.1.2.g (@Catalog.tokens ρ.1.1.2.g ρ.1.1.2.C)) (@Catalog.Sym ρ.1.1.2.g (@Catalog.tokens ρ.1.1.2.g ρ.1.1.2.C))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun
     (ρ : PUnit.{1}) => Frame) => Type) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Type) => Finite ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
     Frame) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Type) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) PUnit.unit capture) x11) x12) x13))) x13)) i)) w) ((fun (w : Oracle.World) => @FMeasure.eval x11
     (@FMeasure.count x11 (@Finset.univ x11 (@Fintype.ofFinite x11 (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2)
     (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit x11) x12))))) fun (i : x11) => (fun (i : x11) (w : Oracle.World) => ∑ i_1 : @SlotList.I (@Catalog.Slot capture.g (@Catalog.tokens capture.g capture.C)) (@Ctx.toSlotList
     (@Catalog.Slot capture.g (@Catalog.tokens capture.g capture.C)) (@Catalog.Sym capture.g (@Catalog.tokens capture.g capture.C)) (x13 i)), @Db.rate (@Catalog.Slot capture.g (@Catalog.tokens capture.g capture.C)) (@Catalog.Sym capture.g
     (@Catalog.tokens capture.g capture.C)) capture.K (@Reader.table capture.toPalette capture.extra capture.book capture.reader w) (@SlotList.slot (@Catalog.Slot capture.g (@Catalog.tokens capture.g capture.C)) (@Ctx.toSlotList
     (@Catalog.Slot capture.g (@Catalog.tokens capture.g capture.C)) (@Catalog.Sym capture.g (@Catalog.tokens capture.g capture.C)) (x13 i)) i_1)) i w) w) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _
      let q10 := contexts z
      have q37 := fun (q21 : ShelfModel.Stage) => have q35 := (fun (q22 : ShelfModel.Sample → Frame) (q23 : Rep q21 z.f q22) => have q33 := (fun (q24 : Reidx q21) (q25 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q22
        (q24.run i)).C))) (q26 : Rep q24.stage (Stage.pi c) q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q24.stage)
        (@Transfer.tr_std q24.stage Type Oracle.World) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q27 (@Transfer.tr_std q24.stage Type ℝ) :);
        have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q22 (q24.run i)) (@Transfer.Prog.models_empty q24.stage)
        (Rep.reidx q23 q24) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q10 _ (Stage.pi c) _ q25 q30 q26 :); have q32 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ w =>
        ∑ i, Db.rate (ρ.1.2.reader.table w) (ρ.2.slot i)) _ Oracle.Read _ q31 q29 :); (Transfer.doneBase q24.stage _ q32 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q21 _ _ _ _ (@Transfer.Prog.models_push q21
        (PUnit.{1}) _ _ _ z.f _ q22 (@Transfer.Prog.models_empty q21) q23)) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type 2) Frame) q35 :)
      have q51 := @Oracle.blend._proof_1 I (HMeasure.count (HFinset.univ I)) r
      have q109 := fun (q1 : ShelfModel.Stage) => have q107 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q105 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 I q4) => have q6 := (Transfer.tr_fact
        (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q4 (@Transfer.Prog.models_empty q1) q5)) :); have q104 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), Finite (q4
        (q7.run i))) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q4 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q5 q7) :); have q11 := (Transfer.Prog.models_push _
        (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q10 _ (fun i => Ctx (Catalog.Sym (Catalog.tokens (q2 (q7.run i)).C))) q9 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
        (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx q1 _ _ z.f q2 q3 q7))) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q103 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q4
        (q7.run (q13.run i)) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q7.run (q13.run i))).C))) (q15 : Rep q13.stage c q14) => have q97 := (fun (q16 : Obj.El Oracle.Worlds) (q17 : Reidx q13.stage) (q18 : ShelfModel.Sample → Oracle.World)
        (q19 : Rep q17.stage q16 q18) => have q20 := (@ieval._proof_1 Oracle.Worlds (fixed ℝ) (rateRead (Stage.pi c)) q16 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q7.run (q13.run
        (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q17) :); have q40 := (fun (q39 : ShelfModel.Sample) => q8 (q13.run (q17.run q39)) :);
        have q41 := (@Transfer.Prog.models_assumeProof q17.stage ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) I) qi1 (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q13.run (q17.run i)))⟩, q4 (q7.run (q13.run (q17.run i)))⟩) q40
        (@Transfer.Prog.models_push _ _ _ _ _ I _ _ q38 (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx q5 q7) q13) q17)) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C)))
        (Arr I q10) _ c _ (fun i => q14 (q17.run i)) q41 (@Rep.reidx _ _ _ c q14 q15 q17) :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@pi._proof_2 z _ qi1 c) _ q42 :); have q44 := (@Transfer.Prog.models_push q17.stage
        ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Stage.pi c) (fun i => ⟨PUnit.unit, q2 (q7.run (q13.run
        (q17.run i)))⟩) (fun (i : ShelfModel.Sample) => @Ctx.pi (Catalog.Slot (Catalog.tokens (q2 (q7.run (q13.run (q17.run i)))).C)) (Catalog.Sym (Catalog.tokens (q2 (q7.run (q13.run (q17.run i)))).C)) (q4 (q7.run (q13.run (q17.run i))))
        (Fintype.ofFinite (q4 (q7.run (q13.run (q17.run i))))) (q14 (q17.run i))) q38 q43 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q37) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q17.stage) (@Transfer.tr_std q17.stage Type Oracle.World) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q46 (@Transfer.tr_std q17.stage Type ℝ) :); have q48 := (@Transfer.Prog.models_push q17.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds
        (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (fixed ℝ)) (rateRead
        (Stage.pi c)) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun (i : ShelfModel.Sample) => fun (w : Oracle.World) => @Finset.sum (@SlotList.I (Catalog.Slot (Catalog.tokens (q2 (q7.run (q13.run (q17.run i)))).C)) (@Ctx.toSlotList
        (Catalog.Slot (Catalog.tokens (q2 (q7.run (q13.run (q17.run i)))).C)) (Catalog.Sym (Catalog.tokens (q2 (q7.run (q13.run (q17.run i)))).C)) (@Ctx.pi (Catalog.Slot (Catalog.tokens (q2 (q7.run (q13.run (q17.run i)))).C)) (Catalog.Sym
        (Catalog.tokens (q2 (q7.run (q13.run (q17.run i)))).C)) (q4 (q7.run (q13.run (q17.run i)))) (Fintype.ofFinite (q4 (q7.run (q13.run (q17.run i))))) (q14 (q17.run i))))) ℝ _ Finset.univ (fun (x41 : @SlotList.I (Catalog.Slot
        (Catalog.tokens (q2 (q7.run (q13.run (q17.run i)))).C)) (@Ctx.toSlotList (Catalog.Slot (Catalog.tokens (q2 (q7.run (q13.run (q17.run i)))).C)) (Catalog.Sym (Catalog.tokens (q2 (q7.run (q13.run (q17.run i)))).C)) (@Ctx.pi
        (Catalog.Slot (Catalog.tokens (q2 (q7.run (q13.run (q17.run i)))).C)) (Catalog.Sym (Catalog.tokens (q2 (q7.run (q13.run (q17.run i)))).C)) (q4 (q7.run (q13.run (q17.run i)))) (Fintype.ofFinite (q4 (q7.run (q13.run (q17.run i)))))
        (q14 (q17.run i))))) => @Db.rate (Catalog.Slot (Catalog.tokens (q2 (q7.run (q13.run (q17.run i)))).C)) (Catalog.Sym (Catalog.tokens (q2 (q7.run (q13.run (q17.run i)))).C)) ((q2 (q7.run (q13.run (q17.run i)))).K) ((q2 (q7.run
        (q13.run (q17.run i)))).reader.table w) (@SlotList.slot (Catalog.Slot (Catalog.tokens (q2 (q7.run (q13.run (q17.run i)))).C)) (@Ctx.toSlotList (Catalog.Slot (Catalog.tokens (q2 (q7.run (q13.run (q17.run i)))).C)) (Catalog.Sym
        (Catalog.tokens (q2 (q7.run (q13.run (q17.run i)))).C)) (@Ctx.pi (Catalog.Slot (Catalog.tokens (q2 (q7.run (q13.run (q17.run i)))).C)) (Catalog.Sym (Catalog.tokens (q2 (q7.run (q13.run (q17.run i)))).C)) (q4 (q7.run (q13.run
        (q17.run i)))) (Fintype.ofFinite (q4 (q7.run (q13.run (q17.run i))))) (q14 (q17.run i)))) x41))) q47 q45 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q16 _ q18 q48 q19 :);
        have q50 := (@ieval._proof_1 Oracle.Worlds (fixed ℝ) (sumRead r) q16 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q4 (q7.run (q13.run (q17.run i))))
        (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q7) q13) q17) :); have q53 := (@Transfer.Prog.models_assumeProof q17.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) qi1 (fun i => ⟨PUnit.unit, q4 (q7.run (q13.run (q17.run i)))⟩) q40 q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HFinset.univ._proof_2 _ qi1) _ q53 :); have q55 := (@Transfer.Prog.models_push q17.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty I) (HFinset.univ I) (fun i => ⟨PUnit.unit, q4 (q7.run (q13.run (q17.run i)))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q4 (q7.run (q13.run (q17.run i)))) (Fintype.ofFinite (q4
        (q7.run (q13.run (q17.run i)))))) q52 q54 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 I (HFinset.univ I)) _ q55 :); have q57 := (@Transfer.Prog.models_push q17.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
        FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (HMeasure.count (HFinset.univ I)) (fun i => ⟨PUnit.unit, q4 (q7.run (q13.run (q17.run i)))⟩) (fun
        (i : ShelfModel.Sample) => @FMeasure.count (q4 (q7.run (q13.run (q17.run i)))) (@Finset.univ (q4 (q7.run (q13.run (q17.run i)))) (Fintype.ofFinite (q4 (q7.run (q13.run (q17.run i))))))) q52 q56 :); have q90 := (fun (q58 : Obj.El I)
        (q59 : Reidx q17.stage) (q60 : (i : ShelfModel.Sample) → q4 (q7.run (q13.run (q17.run (q59.run i))))) (q61 : Rep q59.stage q58 q60) => have q78 := (fun (q62 : ShelfModel.Stage) => have q76 := (fun (q63 : ShelfModel.Sample → Frame)
        (q64 : Rep q62 z.f q63) => have q74 := (fun (q65 : Reidx q62) (q66 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q63 (q65.run i)).C))) (q67 : Rep q65.stage (ieval c q58) q66) =>
        have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q65.stage) (@Transfer.tr_std q65.stage Type Oracle.World) :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q68 (@Transfer.tr_std q65.stage Type ℝ) :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q69 :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q63 (q65.run i)) (@Transfer.Prog.models_empty q65.stage) (Rep.reidx q64 q65) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Ctx
        (Catalog.Sym (Catalog.tokens ρ.2.C))) q10 _ (ieval c q58) _ q66 q71 q67 :); have q73 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ w => ∑ i, Db.rate (ρ.1.2.reader.table w) (ρ.2.slot i)) _ Oracle.Read _ q72 q70 :);
        (Transfer.doneBase q65.stage _ q73 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q62 _ _ _ _ (@Transfer.Prog.models_push q62 (PUnit.{1}) _ _ _ z.f _ q63 (@Transfer.Prog.models_empty q62) q64)) q74 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62 (Type 2) Frame) q76 :) :); have q79 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q7) q13) q17) q59 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ I _ (fun i => q4 (q7.run (q13.run (q17.run (q59.run i))))) (@Transfer.Prog.models_empty q59.stage) q79 :); have q81 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q17) q59 :);
        have q82 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q7.run (q13.run (q17.run (q59.run i))))) (@Transfer.Prog.models_empty q59.stage) q81 :); have q83 := (Transfer.Prog.rep_readType _
        (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q10 _ (fun i => Ctx (Catalog.Sym (Catalog.tokens (q2 (q7.run (q13.run
        (q17.run (q59.run i))))).C))) q80 q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I q10) _ c _ (fun i => q14 (q17.run (q59.run i))) q84 (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q14 q15 q17) q59) :);
        have q86 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q58 _ q60 q85 q61 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q10 c q58) _ q86 :); have q88 := (@Transfer.Prog.models_push q59.stage
        ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (ieval c q58) (fun i => ⟨PUnit.unit, q2 (q7.run (q13.run
        (q17.run (q59.run i))))⟩) (fun i => q14 (q17.run (q59.run i)) (q60 i)) q82 q87 :); (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q78) _ q88 :) :); have q91 := (opack_rep _ Oracle.Read (fun i => rateRead (ieval c i)) _ _
        (fun i i_1 w => ∑ i_2, Db.rate ((q2 (q7.run (q13.run (q17.run i)))).reader.table w) ((q14 (q17.run i) i_1).slot i_2)) (Rep.reidx (Rep.reidx (Rep.reidx q5 q7) q13) q17) (@Transfer.Prog.rep_readType _ _ _ _ _ q47) q90 :);
        have q92 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Oracle.World → ℝ) (Arr I Oracle.Read) _ r _ (fun i i_1 w => ∑ i_2, Db.rate ((q2 (q7.run (q13.run (q17.run i)))).reader.table w) ((q14 (q17.run i) i_1).slot i_2)) q57 q91 :);
        have q93 := (@Transfer.Prog.models_push q17.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (fixed ℝ)) (sumRead r) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun (i : ShelfModel.Sample) => fun (w : Oracle.World) =>
        @FMeasure.eval (q4 (q7.run (q13.run (q17.run i)))) (@FMeasure.count (q4 (q7.run (q13.run (q17.run i)))) (@Finset.univ (q4 (q7.run (q13.run (q17.run i)))) (Fintype.ofFinite (q4 (q7.run (q13.run (q17.run i))))))) (fun i_1 =>
        ∑ i_2, Db.rate ((q2 (q7.run (q13.run (q17.run i)))).reader.table w) ((q14 (q17.run i) i_1).slot i_2))) q47 (Transfer.Prog.rep_read _ _ _ _ _ q51 _ q92) :); have q94 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) Oracle.Worlds _ q16 _ q18 q93 q19 :); have q95 := (Transfer.tr_eq _ _ (ieval (rateRead (Stage.pi c)) q16) (ieval (sumRead r) q16) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q49)
        (Transfer.Prog.rep_read _ _ _ _ _ q50 _ q94) :); (Transfer.tr_arrow _ _ _ _ (@Transfer.tr_const q17.stage True) q95 :) :); have q98 := (@Transfer.tr_all q13.stage Oracle.Worlds (fun i => Oracle.World) (fun w => True → ieval
        (rateRead (Stage.pi c)) w = ieval (sumRead r) w) (fun (i : ShelfModel.Sample) => fun (w : Oracle.World) => True → @Eq ℝ (@Finset.sum (@SlotList.I (Catalog.Slot (Catalog.tokens (q2 (q7.run (q13.run i))).C)) (@Ctx.toSlotList
        (Catalog.Slot (Catalog.tokens (q2 (q7.run (q13.run i))).C)) (Catalog.Sym (Catalog.tokens (q2 (q7.run (q13.run i))).C)) (@Ctx.pi (Catalog.Slot (Catalog.tokens (q2 (q7.run (q13.run i))).C)) (Catalog.Sym (Catalog.tokens (q2 (q7.run
        (q13.run i))).C)) (q4 (q7.run (q13.run i))) (Fintype.ofFinite (q4 (q7.run (q13.run i)))) (q14 i)))) ℝ _ Finset.univ (fun (x32 : @SlotList.I (Catalog.Slot (Catalog.tokens (q2 (q7.run (q13.run i))).C)) (@Ctx.toSlotList (Catalog.Slot
        (Catalog.tokens (q2 (q7.run (q13.run i))).C)) (Catalog.Sym (Catalog.tokens (q2 (q7.run (q13.run i))).C)) (@Ctx.pi (Catalog.Slot (Catalog.tokens (q2 (q7.run (q13.run i))).C)) (Catalog.Sym (Catalog.tokens (q2 (q7.run (q13.run i))).C))
        (q4 (q7.run (q13.run i))) (Fintype.ofFinite (q4 (q7.run (q13.run i)))) (q14 i)))) => @Db.rate (Catalog.Slot (Catalog.tokens (q2 (q7.run (q13.run i))).C)) (Catalog.Sym (Catalog.tokens (q2 (q7.run (q13.run i))).C)) ((q2 (q7.run
        (q13.run i))).K) ((q2 (q7.run (q13.run i))).reader.table w) (@SlotList.slot (Catalog.Slot (Catalog.tokens (q2 (q7.run (q13.run i))).C)) (@Ctx.toSlotList (Catalog.Slot (Catalog.tokens (q2 (q7.run (q13.run i))).C)) (Catalog.Sym
        (Catalog.tokens (q2 (q7.run (q13.run i))).C)) (@Ctx.pi (Catalog.Slot (Catalog.tokens (q2 (q7.run (q13.run i))).C)) (Catalog.Sym (Catalog.tokens (q2 (q7.run (q13.run i))).C)) (q4 (q7.run (q13.run i))) (Fintype.ofFinite (q4 (q7.run
        (q13.run i)))) (q14 i))) x32))) (@FMeasure.eval (q4 (q7.run (q13.run i))) (@FMeasure.count (q4 (q7.run (q13.run i))) (@Finset.univ (q4 (q7.run (q13.run i))) (Fintype.ofFinite (q4 (q7.run (q13.run i)))))) (fun i_1 => ∑ i_2, Db.rate
        ((q2 (q7.run (q13.run i))).reader.table w) ((q14 i i_1).slot i_2)))) (@Transfer.tr_std q13.stage Type Oracle.World) q97 :); have q101 := (fun (q99 : ShelfModel.Sample) => @q0 (q2 (q7.run (q13.run q99))) _ (q8 (q13.run q99))
        (q14 q99) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q98 q101) :) :); (Transfer.discharge _ _ (Arr I q10) _ _ q12 q103 :) :); (Transfer.dischargeProof _ _ _ qi1 _ q6 q104 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 (Type 1) Type) q105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q107 :)
      exact Transfer.doneClose _ _ q109); rename_i qc1 qc0; clear I qc1 qc0 c h r hr; intro capture I _ c); simp [Ctx.pi, Fintype.sum_sigma]
