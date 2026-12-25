-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Pair
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Smelt

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod FQ.Input.pair FQ.Input.pairShape FQ.Input.reg HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

open HX
namespace Batch

private theorem lock_invoice {F : Frame} {a : Shape F.g}
    (x : Bundle F.C.tokens a) (v : V F)
    (t : Test (F.K.ports v) a.Label) (ht : t.Bounded (hurdle F v)) (w) :
    (Kiln.glass x v t).invoice w =
      (F.reader.table w).fare v (.tap x.ctx (hurdle F v) _root_.id) -
      (F.reader.table w).fare v (⟨0,t⟩ : Tape x.ctx _) := by
  simp [Kiln.glass,Mold.invoice,Mold.lock,Mold.stamp]
  congr 1
  have h : t ≤ Test.exact (hurdle F v) _root_.id := by
    rw [← Test.pull_id t]; exact ht.pull_le (Test.exact_le.mp le_rfl)
  exact le_antisymm
    ((F.reader.blanket w).mono x.ctx v (add_le_add le_rfl (Test.add_le.mpr ⟨h,le_rfl⟩)))
    ((F.reader.blanket w).mono x.ctx v (add_le_add le_rfl (Test.add_le.mp le_rfl).2))

variable (x : Batch a) (ω : Oracle.Eye) (i : z.loc)

set_option maxHeartbeats 4000000 in
/-- Glass principle. The price of the glass test is codimension. -/
private theorem glass_reads (h : x.Ready) {m : Scene (hot z i) a} {U} (s : Shows (ω:=ω) m U)
    (r : Reel x.stage (hot z i))
    (e : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × (delta% ρ.2).K.V) × Shape (delta% (delta% ρ.1).2).g) × Mold (delta% (delta% (delta% ρ.1).1).2) (some (delta% (delta% ρ.1).2)) (delta% ρ.2)) × Bundle
      (Catalog.tokens (delta% (delta% (delta% (delta% ρ.1).1).1).2).C) (delta% (delta% ρ.1).2)) × Tape (Bundle.ctx (delta% ρ.2)) (Clock.ports (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K (some
      (delta% (delta% (delta% (delta% ρ.1).1).1).2)))) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) = Kiln.glass (delta% (delta% ρ.1).2) (some (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2))
      (delta% ρ.2).t ∧ (delta% ρ.2).s = 0 ∧ Test.Bounded (delta% ρ.2).t (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).depth) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × (delta% ρ.2).K.V) × Shape
      (delta% (delta% ρ.1).2).g) × Mold (delta% (delta% (delta% ρ.1).1).2) (some (delta% (delta% ρ.1).2)) (delta% ρ.2)) × Bundle (Catalog.tokens (delta% (delta% (delta% (delta% ρ.1).1).1).2).C) (delta% (delta% ρ.1).2)) (fun ρ => Tape
      (Bundle.ctx (delta% ρ.2)) (Clock.ports (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K (some (delta% (delta% (delta% (delta% ρ.1).1).1).2)))) (tapes (stage x) (hot z i)) (Transfer.Prog.push
      ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × (delta% ρ.2).K.V) × Shape (delta% (delta% ρ.1).2).g) × Mold (delta% (delta% (delta% ρ.1).1).2) (some (delta% (delta% ρ.1).2)) (delta% ρ.2)) (fun ρ => Bundle (Catalog.tokens
      (delta% (delta% (delta% (delta% ρ.1).1).1).2).C) (delta% (delta% ρ.1).2)) (batches a) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × (delta% ρ.2).K.V) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Mold
      (delta% (delta% (delta% ρ.1).1).2) (some (delta% (delta% ρ.1).2)) (delta% ρ.2)) (scenes (hot z i) a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × (delta% ρ.2).K.V) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (Input.shapes z)
      (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => (delta% ρ.2).K.V) (Input.loc z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) i) (delta% a.1)) m) x) r))) :
    Reads z ω r.reader ((x.pane ω (hot z i) h).dim - U.dim) := by
  have l := (x.image_record ω (hot z i) h (HX.Knobs.id a)).reads
  rw [Zone.image_id] at l
  convert (l.sub s.reads) using 1
  (suffices q0 : ∀ (F : Frame) (i : F.K.V) (capture : Shape F.g) {m : Mold F (some i) capture} (x : Bundle (Catalog.tokens F.C) capture) (r : Tape (α := Catalog.Sym (Catalog.tokens F.C)) (Bundle.ctx x) (Clock.ports F.K
     (some i))), m = Kiln.glass x (some i) (r.t (α := Catalog.Sym (Catalog.tokens F.C))) ∧ r.s (α := Catalog.Sym (Catalog.tokens F.C)) = OfNat.ofNat (nat_lit 0) ∧ Test.Bounded (r.t (α := Catalog.Sym (Catalog.tokens F.C))) F.depth → (fun
     (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens F.C)) (F.reader.table (E := F.extra) (book := F.book) w) (some i) r) = (fun (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens F.C)) (F.reader.table
     (E := F.extra) (book := F.book) w) (some i) (Tape.tap (α := Catalog.Sym (Catalog.tokens F.C)) (Bundle.ctx x) (hurdle F (some i)) (X := Shot.Dest (X := (Bundle.ctx x).Ω (α := Catalog.Sym
     (Catalog.tokens F.C))) { Dest := Shape.Label capture, fn := DFunLike.coe (F := Shape.Label capture →+ Shape.Label capture) (β := fun (x : Shape.Label capture) => Shape.Label capture) (liftHom LinearMap.id) : Shot ((Bundle.ctx x).Ω
     (α := Catalog.Sym (Catalog.tokens F.C))) }) (Shot.fn { Dest := Shape.Label capture, fn := DFunLike.coe (F := Shape.Label capture →+ Shape.Label capture) (β := fun (x : Shape.Label capture) => Shape.Label capture)
                                                              (liftHom LinearMap.id) : Shot ((Bundle.ctx x).Ω (α := Catalog.Sym (Catalog.tokens F.C))) }))) - Mold.invoice m from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Frame
      let q15 := Input.shapes z
      let q18 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f
      let q19 := hot z i
      let q37 := stage x
      let q41 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) q18 q37
      let q47 := tapes q37 q19
      let q68 := span q19
      let q69 := Scan.tap (scan x (Knobs.id a)) q19 q68
      let q70 := Reel.reader q69
      have q71 := @instSubElArrFixed._proof_1 Oracle.Worlds ℝ Real.instSub q70 (Scene.invoice m)
      have q73 := @Scan.tap._proof_1 z q37 (scan x (Knobs.id a)) q19 q68
      let q76 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) q18 q19
      let q86 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds
      have q109 := fun (q1 : ShelfModel.Stage) => have q107 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q105 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q103 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → (q2 (q5.run (q7.run i))).K.V) (q9 : Rep q7.stage i q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run i)))
        (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q10 :); have q102 := (fun (q12 : Reidx q7.stage) (q13 : (i : ShelfModel.Sample) → Shape
        (q2 (q5.run (q7.run (q12.run i)))).g) (q14 : Rep q12.stage a.val q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage)
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q12) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (hot._proof_1 z i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q16 (@Rep.reidx _ _ _ i q8 q9 q12)) :);
        have q20 := (@Transfer.Prog.models_push q12.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) q18 q19 (fun i => ⟨PUnit.unit, q2 (q5.run (q7.run (q12.run i)))⟩) (fun i => some (q8 (q12.run i))) q16 q17 :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q15 _ a.val _ q13 q20 q14 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Mold ρ.1.1.2 ρ.1.2 ρ.2) _ _ q21 :); have q100 := (fun (q23 : Reidx q12.stage)
        (q24 : (i : ShelfModel.Sample) → Mold (q2 (q5.run (q7.run (q12.run (q23.run i))))) (some (q8 (q12.run (q23.run i)))) (q13 (q23.run i))) (q25 : Rep q23.stage m q24) => have q26 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q7) q12) q23 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q12.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q26 :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q15 _ a.val _ (fun i => q13 (q23.run i)) q27 (Rep.reidx q14 q23) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q28 :); have q99 := (fun (q30 : Reidx q23.stage) (q31 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q5.run (q7.run (q12.run (q23.run (q30.run i)))))).C) (q13 (q23.run (q30.run i))))
        (q32 : Rep q30.stage x q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q12.run (q23.run (q30.run i)))))) (@Transfer.Prog.models_empty q30.stage)
        (@Rep.reidx _ q4 _ z.f _ q26 q30) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q15 _ a.val _ (fun i => q13 (q23.run (q30.run i))) q33 (Rep.reidx (Rep.reidx q14 q23) q30) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ q31 q34 q32 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ q35 :);
        have q38 := (@Transfer.Prog.models_push q30.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) q18 q37 (fun i => ⟨PUnit.unit, q2 (q5.run (q7.run (q12.run (q23.run (q30.run i)))))⟩)
        (fun i => Bundle.ctx (q31 i)) q33 q36 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K.V) (Input.loc z) _ i _ (fun i => q8 (q12.run (q23.run (q30.run i)))) q33 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _
        (@Rep.reidx _ _ _ i q8 q9 q12) q23) q30) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (hot._proof_1 z i) _ q39 :); have q42 := (@Transfer.Prog.models_push q30.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
        (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) q41 q19 (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q7.run (q12.run (q23.run (q30.run i)))))⟩, Bundle.ctx (q31 i)⟩) (fun i => some (q8 (q12.run (q23.run
        (q30.run i))))) q38 q40 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q42 :); have q98 := (fun (q44 : Reidx q30.stage) (q45 : (i : ShelfModel.Sample) → Tape (Bundle.ctx (q31
        (q44.run i))) (Clock.ports (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run i))))))).K (some (q8 (q12.run (q23.run (q30.run (q44.run i)))))))) (q46 : Rep q44.stage r q45) => have q48 := (Rep.reidx (@Rep.reidx _ _ _ i _
        (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q8 q9 q12) q23) q30) q44 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run i)))))))
        (@Transfer.Prog.models_empty q44.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q26 q30) q44) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K.V) (Input.loc z) _ i _ (fun i => q8 (q12.run (q23.run (q30.run
        (q44.run i))))) q49 q48 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q15 _ a.val _ (fun i => q13 (q23.run (q30.run (q44.run i)))) q50 (@Rep.reidx _ q15 _ a.val _ (Rep.reidx (Rep.reidx q14 q23) q30) q44) :);
        have q52 := (Transfer.Prog.models_push _ (fun ρ => Mold ρ.1.1.2 (some ρ.1.2) ρ.2) (scenes q19 a) _ m _ (fun i => q24 (q30.run (q44.run i))) q51 (@Rep.reidx _ _ _ m _ (@Rep.reidx _ _ _ m q24 q25 q30) q44) :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.1.2.C) ρ.1.2) (batches a) _ x _ (fun i => q31 (q44.run i)) q52 (@Rep.reidx _ _ _ x q31 q32 q44) :); have q54 := (Transfer.Prog.models_push _ (fun ρ =>
        Tape (Bundle.ctx ρ.2) (Clock.ports ρ.1.1.1.1.2.K (some ρ.1.1.1.2))) q47 _ r _ q45 q53 q46 :); have q55 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.1.2 = Kiln.glass ρ.1.2
        (some ρ.1.1.1.1.2) ρ.2.t ∧ ρ.2.s = 0 ∧ Test.Bounded ρ.2.t ρ.1.1.1.1.1.2.depth) _ _ q54 :); have q97 := (fun (q56 : Reidx q44.stage) (q57 : ∀ (i : ShelfModel.Sample), q24 (q30.run (q44.run (q56.run i))) = Kiln.glass (q31 (q44.run
        (q56.run i))) (some (q8 (q12.run (q23.run (q30.run (q44.run (q56.run i))))))) (q45 (q56.run i)).t ∧ (q45 (q56.run i)).s = 0 ∧ Test.Bounded (q45 (q56.run i)).t (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run
        (q56.run i)))))))).depth) => let q58 := (q56.stage :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i))))))))
        (@Transfer.Prog.models_empty q58) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q26 q30) q44) q56) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q15 _ a.val _ (fun i => q13 (q23.run
        (q30.run (q44.run (q56.run i))))) q59 (@Rep.reidx _ q15 _ a.val _ (@Rep.reidx _ q15 _ a.val _ (Rep.reidx (Rep.reidx q14 q23) q30) q44) q56) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2)
        (batches a) _ x _ (fun i => q31 (q44.run (q56.run i))) q60 (Rep.reidx (@Rep.reidx _ _ _ x q31 q32 q44) q56) :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ q61 :);
        have q63 := (@Transfer.Prog.models_push q58 ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) q18 q37 (fun i => ⟨PUnit.unit, q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run
        (q56.run i)))))))⟩) (fun i => Bundle.ctx (q31 (q44.run (q56.run i)))) q59 q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (hot._proof_1 z i) _ (@Transfer.Prog.models_push q58 _ _ _ q18 i _ _ q59
        (@Rep.reidx _ _ _ i _ q48 q56)) :); have q65 := (@Transfer.Prog.models_push q58 ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) q41 q19 (fun i => ⟨⟨PUnit.unit, q2
        (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))⟩, Bundle.ctx (q31 (q44.run (q56.run i)))⟩) (fun i => some (q8 (q12.run (q23.run (q30.run (q44.run (q56.run i))))))) q63 q64 :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) q47 _ r _ (fun i => q45 (q56.run i)) q65 (@Rep.reidx _ q47 _ r q45 q46 q56) :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Reel.reader._proof_1 z q37 q19 r) _ q66 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q58)
        (@Transfer.tr_std q58 Type Oracle.World) :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (@span._proof_1 z q19) _ (@Transfer.Prog.models_push q58 _ _ _ q18 q19 _ _ q59 q64) :); have q75 := (@Transfer.Prog.models_push q58
        ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) q18 q19 (fun i => ⟨PUnit.unit, q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))⟩) (fun i => some (q8 (q12.run (q23.run (q30.run (q44.run
        (q56.run i))))))) q59 q64 :); have q77 := (@Transfer.Prog.models_push q58 ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) q76 q37 (fun i => ⟨⟨PUnit.unit, q2 (q5.run
        (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))⟩, some (q8 (q12.run (q23.run (q30.run (q44.run (q56.run i))))))⟩) (fun i => Bundle.ctx (q31 (q44.run (q56.run i)))) q75 q62 :); have q78 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ q68 _ (fun i => hurdle (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))) (some (q8 (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))) q77 q74 :);
        have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_1 z a) _ q60 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q15 _ a.val _ (fun i => q13 (q23.run (q30.run (q44.run (q56.run i))))) q61
        (@Rep.reidx _ q15 _ a.val _ (@Rep.reidx _ q15 _ a.val _ (Rep.reidx (Rep.reidx q14 q23) q30) q44) q56) :); have q81 := (@Transfer.Prog.models_push q58 ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.1.2 ρ.2) (Input.Map z a a) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ =>
        Shape ρ.1.1.2.g) q15 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
        Shape ρ.2.g) q15 q18 a.val) x) a.val) (Knobs.id a) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))⟩, q13 (q23.run (q30.run (q44.run (q56.run i))))⟩, q31 (q44.run (q56.run i))⟩, q13
        (q23.run (q30.run (q44.run (q56.run i))))⟩) (fun i => LinearMap.id) q80 q79 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@scan._proof_1 z a x a (Knobs.id a)) _ q81 :); have q83 := (@Transfer.Prog.models_push q58
        ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) (scans q37) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx
        (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) q76 q37) q68) (scan x
        (Knobs.id a)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))⟩, some (q8 (q12.run (q23.run (q30.run (q44.run (q56.run i))))))⟩, Bundle.ctx (q31 (q44.run (q56.run i)))⟩, hurdle (q2
        (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))) (some (q8 (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))⟩) (fun i =>
        { Dest := Shape.Label (q13 (q23.run (q30.run (q44.run (q56.run i))))), fn := DFunLike.coe (liftHom LinearMap.id) }) q78 q82 :); have q84 := (@Transfer.Prog.models_push q58 ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
        (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) q47 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V)
        (modes z) q41 q19) q69 (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))⟩, Bundle.ctx (q31 (q44.run (q56.run i)))⟩, some (q8 (q12.run (q23.run (q30.run (q44.run (q56.run i))))))⟩) (fun
        (i : ShelfModel.Sample) => Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).C)) (Bundle.ctx (q31 (q44.run (q56.run i)))) (hurdle (q2 (q5.run (q7.run (q12.run
        (q23.run (q30.run (q44.run (q56.run i)))))))) (some (q8 (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))) (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run
        (q56.run i)))))))).C)) (Bundle.ctx (q31 (q44.run (q56.run i))))) { Dest := Shape.Label (g := (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).g) (q13 (q23.run (q30.run (q44.run
                                                                             (q56.run i))))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).g) (q13 (q23.run (q30.run
                                                                             (q44.run (q56.run i))))) →+ Shape.Label (g := (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).g) (q13 (q23.run (q30.run (q44.run
                                                                             (q56.run i)))))) (β := fun (x : Shape.Label (g := (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).g) (q13 (q23.run (q30.run (q44.run
                                                                             (q56.run i)))))) => Shape.Label (g := (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).g) (q13 (q23.run (q30.run (q44.run
                                                                             (q56.run i)))))) (liftHom LinearMap.id) })
        (Shot.fn { Dest := Shape.Label (g := (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).g) (q13 (q23.run (q30.run (q44.run (q56.run i))))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q5.run (q7.run
                     (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).g) (q13 (q23.run (q30.run (q44.run (q56.run i))))) →+ Shape.Label (g := (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).g) (q13 (q23.run
                     (q30.run (q44.run (q56.run i)))))) (β := fun (x : Shape.Label (g := (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).g) (q13 (q23.run (q30.run (q44.run (q56.run i)))))) => Shape.Label (g := (q2
                     (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).g) (q13 (q23.run (q30.run (q44.run (q56.run i)))))) (liftHom LinearMap.id) })) q65 (Transfer.Prog.rep_read _ _ _ _ _ q73 _ q83) :);
        have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z q37 q19 q69) _ q84 :); have q87 := (@Transfer.Prog.models_push q58 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) (NSA.Arr Oracle.Worlds (fixed ℝ)) q86 q70
        (fun i => ⟨PUnit.unit, Oracle.World⟩) (fun (i : ShelfModel.Sample) (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).C)) (c := Bundle.ctx (q31
        (q44.run (q56.run i)))) (Reader.table (E := (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).extra) (book := (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).book) (q2 (q5.run
        (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).reader w) (some (q8 (q12.run (q23.run (q30.run (q44.run (q56.run i))))))) (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q5.run (q7.run (q12.run (q23.run (q30.run
        (q44.run (q56.run i)))))))).C)) (Bundle.ctx (q31 (q44.run (q56.run i)))) (hurdle (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))) (some (q8 (q12.run (q23.run (q30.run (q44.run (q56.run i))))))))
        (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).C)) (Bundle.ctx (q31 (q44.run
        (q56.run i))))) { Dest := Shape.Label (g := (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).g) (q13 (q23.run (q30.run (q44.run (q56.run i))))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q5.run
                            (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).g) (q13 (q23.run (q30.run (q44.run (q56.run i))))) →+ Shape.Label (g := (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).g)
                            (q13 (q23.run (q30.run (q44.run (q56.run i)))))) (β := fun (x : Shape.Label (g := (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).g) (q13 (q23.run (q30.run (q44.run (q56.run i)))))) =>
                            Shape.Label (g := (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).g) (q13 (q23.run (q30.run (q44.run (q56.run i)))))) (liftHom LinearMap.id) })
        (Shot.fn { Dest := Shape.Label (g := (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).g) (q13 (q23.run (q30.run (q44.run (q56.run i))))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q5.run (q7.run
                     (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).g) (q13 (q23.run (q30.run (q44.run (q56.run i))))) →+ Shape.Label (g := (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).g) (q13 (q23.run
                     (q30.run (q44.run (q56.run i)))))) (β := fun (x : Shape.Label (g := (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).g) (q13 (q23.run (q30.run (q44.run (q56.run i)))))) => Shape.Label (g := (q2
                     (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).g) (q13 (q23.run (q30.run (q44.run (q56.run i)))))) (liftHom LinearMap.id) }))) q72 q85 :); have q88 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.2.g) q15 _ a.val _ (fun i => q13 (q23.run (q30.run (q44.run (q56.run i))))) q75 (@Rep.reidx _ q15 _ a.val _ (@Rep.reidx _ q15 _ a.val _ (Rep.reidx (Rep.reidx q14 q23) q30) q44) q56) :); have q89 := (Rep.reidx
        (@Rep.reidx _ _ _ m _ (@Rep.reidx _ _ _ m q24 q25 q30) q44) q56 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Mold ρ.1.1.2 ρ.1.2 ρ.2) (scenes q19 a) _ m _ (fun i => q24 (q30.run (q44.run (q56.run i)))) q88 q89 :);
        have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (@Scene.invoice._proof_1 z a q19 m) _ q90 :); have q92 := (@Transfer.Prog.models_push q58 ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => ρ.1.2 → ℝ) (NSA.Arr Oracle.Worlds
        (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) (NSA.Arr Oracle.Worlds (fixed ℝ)) q86 q70) (Scene.invoice m) (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → ℝ)
        (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit Oracle.World) fun (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).C))
        (c := Bundle.ctx (q31 (q44.run (q56.run i)))) (Reader.table (E := (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).extra) (book := (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run
        (q56.run i)))))))).book) (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).reader w) (some (q8 (q12.run (q23.run (q30.run (q44.run (q56.run i))))))) (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q5.run
        (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).C)) (Bundle.ctx (q31 (q44.run (q56.run i)))) (hurdle (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))) (some (q8 (q12.run (q23.run (q30.run
        (q44.run (q56.run i)))))))) (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).C)) (Bundle.ctx (q31 (q44.run
        (q56.run i))))) { Dest := Shape.Label (g := (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).g) (q13 (q23.run (q30.run (q44.run (q56.run i))))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q5.run
                            (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).g) (q13 (q23.run (q30.run (q44.run (q56.run i))))) →+ Shape.Label (g := (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).g)
                            (q13 (q23.run (q30.run (q44.run (q56.run i)))))) (β := fun (x : Shape.Label (g := (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).g) (q13 (q23.run (q30.run (q44.run (q56.run i)))))) =>
                            Shape.Label (g := (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).g) (q13 (q23.run (q30.run (q44.run (q56.run i)))))) (liftHom LinearMap.id) })
        (Shot.fn { Dest := Shape.Label (g := (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).g) (q13 (q23.run (q30.run (q44.run (q56.run i))))), fn := DFunLike.coe (F := Shape.Label (g := (q2 (q5.run (q7.run
                     (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).g) (q13 (q23.run (q30.run (q44.run (q56.run i))))) →+ Shape.Label (g := (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).g) (q13 (q23.run
                     (q30.run (q44.run (q56.run i)))))) (β := fun (x : Shape.Label (g := (q2 (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).g) (q13 (q23.run (q30.run (q44.run (q56.run i)))))) => Shape.Label (g := (q2
                     (q5.run (q7.run (q12.run (q23.run (q30.run (q44.run (q56.run i)))))))).g) (q13 (q23.run (q30.run (q44.run (q56.run i)))))) (liftHom LinearMap.id) }))) (fun i => Mold.invoice (q24 (q30.run (q44.run
        (q56.run i))))) q87 q91 :); have q93 := (Transfer.tr_eq _ _ (Reel.reader r) _ _ _ q67 (Transfer.Prog.rep_read _ _ _ _ _ q71 _ q92) :); have q95 := (fun (q94 : ShelfModel.Sample) => q0 _ _ _ _ _ (q57 q94) :); (Transfer.doneBase q58 _
        (Transfer.finish _ _ q93 q95) :) :); (Transfer.dischargeProof _ _ _ e _ q55 q97 :) :); (Transfer.discharge _ _ q47 _ _ q43 q98 :) :); (Transfer.discharge _ _ (batches a) _ _ q29 q99 :) :); (Transfer.discharge _ _
        (scenes q19 a) _ _ q22 q100 :) :); (Transfer.discharge _ _ q15 _ _ q11 q102 :) :); (Transfer.discharge _ _ (Input.loc z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q103 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q105 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q107 :)
      exact Transfer.doneClose _ _ q109); clear x i glass_reads h m U s r e l; intro F i capture m x r e)
  obtain ⟨rfl,d,t⟩ := e
  funext w
  rw [Pi.sub_apply,lock_invoice _ _ _ t]
  rw [← d]
  exact (sub_sub_cancel _ _).symm

set_option maxHeartbeats 4000000 in
/-- Local bar formula via depiction for lost length. -/
theorem pane_roll (h : x.Ready) (d : Tick z.G) :
    ((x.pane ω (hot z i) h).roll (z.G.res d.val)).dim =
      max (z.G.res z.D - z.G.res d.val) 0 * x.rate ω := by
  let f := x.scan (HX.Knobs.id a)
  have s := (depicts_lost ω (hot z i) h.sings d).shows
  rw [Lab.zone_lost] at s
  have mD : z.G.Mod z.D := by (set_option backward.isDefEq.respectTransparency false in
                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                               let q5 := Tropic.Step.one q4
                               have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                               have q8 := And.right (@And.right _ _ (@And.right _ _ (@Input.j_size z)))
                               let q10 := Tropic.Op.sub q4 (Input.D z) (Input.B z)
                               let q11 := Tropic.Op.sub q4 (Input.B z) (Input.l z)
                               let q12 := Tropic.Op.sub q4 (Input.l z) (Input.L z)
                               let q13 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Input.D z) (Tropic.fork q4 2 (fun h => Input.L z) fun h => q10))
                                                                  (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Input.B z) fun h => q11) (Tropic.fork q4 6 (fun h => Input.l z) fun h => q12)) }
                               have q14 := Tropic.spot_intro q4 q13 4 (Input.B z) 15 rfl rfl
                               have q15 := Tropic.spot_intro q4 q13 1 (Input.D z) 15 rfl rfl
                               have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 3 q10 15 rfl rfl) _ _ q14 _ _ q15 (Tropic.Op.subRow q4 (Input.D z) (Input.B z))
                               have q17 := Tropic.spot_intro q4 q13 6 (Input.l z) 15 rfl rfl
                               have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 5 q11 15 rfl rfl) _ _ q17 _ _ q14 (Tropic.Op.subRow q4 (Input.B z) (Input.l z))
                               have q19 := Tropic.spot_intro q4 q13 2 (Input.L z) 15 rfl rfl
                               have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 7 q12 15 rfl rfl) _ _ q19 _ _ q17 (Tropic.Op.subRow q4 (Input.l z) (Input.L z))
                               have q21 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q20)
                               have q22 := And.left (@And.right _ _ (@And.right _ _ (@Input.d_size z)))
                               have q23 := @Iff.mp _ (Tropic.Good q4 true true q10) (Tropic.Op.leSub q4 (Input.D z) (Input.B z)) q22
                               have q24 := Tropic.Lin.ofGood _ _ _ (Input.D z) _ _ _ (Tropic.spot_intro q4 q13 3 q10 15 rfl rfl) q23
                               have q25 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (Input.D z) _ q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q24
                               have q26 := And.right (@And.right _ _ (@And.right _ _ (@Input.d_size z)))
                               have q27 := @Iff.mp _ (Tropic.Good q4 true true q11) (Tropic.Op.leSub q4 (Input.B z) (Input.l z)) q26
                               have q28 := Tropic.Lin.ofGood q4 q13 true (Input.D z) true q11 (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q4 q13 5 q11 15 rfl rfl) q27
                               have q30 := @Iff.mp _ (Tropic.Good q4 true true q12) (Tropic.Op.leSub q4 (Input.l z) (Input.L z)) (And.left q8)
                               have q31 := Tropic.Lin.ofGood _ _ _ (Input.D z) _ _ _ (Tropic.spot_intro q4 q13 7 q12 15 rfl rfl) q30
                               have q45 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) 15 rfl rfl
                               have q47 := fun (q1 : ¬Scale.Mod z.G (Input.D z)) => have q37 := (fun (q34 : Tropic.Good q4 true true (Input.D z)) => have q35 := (Tropic.Step.sign_zero q4 (Input.D z) (@And.left _ _ (@And.right _ _
                                 (@Input.d_size z))) q34 :); (Tropic.Step.cmp_z q4 (Scale.v z.G) (Input.D z) q5 q1 q35 :) :); have q39 := (fun (q9 : ¬Tropic.Promo q4 true (Input.D z) (Input.L z)) => have q29 := (Tropic.Lin.ofNotPromo q4 q13
                                 (Input.D z) true (Input.L z) (Tropic.Pack.spot (Nat.pow 15 2)) q19 q9 :); have q32 := (Tropic.Lin.plus q4 q13 true (Input.D z) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q29 (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 15 7))) q31 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q28 _ q32 :); (Tropic.Lin.finish q4 q13 true (Input.D z) true
                                 (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q4 _ 1 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                 (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot
                                 (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q33) 0 (@Tropic.checked q4 q13 _ 15 rfl rfl) q37 :) :);
                                 have q40 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q39) :); have q41 := (Tropic.Step.cmp_z q4 (Scale.v z.G) (Input.D z) q5 q1 :); have q42 := (Tropic.Step.cmp_link _
                                 (Tropic.Step.two q4) _ _ q40 q41 :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ (Tropic.spot_intro q4 q13 0 q5 15 rfl rfl) (And.right q8) q42 (Tropic.Mag.rootMark q4 (Scale.v z.G)) :);
                                 have q44 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ q15 _ _ q19 q40 q41 (Tropic.Mag.twoMark q4 (Scale.v z.G)) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                 (Tropic.spot_intro q4 q13 0 q5 15 rfl rfl) _ _ q15 q1 q7 _ (Tropic.Mag.plus _ _ _ _ q43 _ q44) q45 :); (Tropic.Mag.finish _ _ q46 :)
                               exact Classical.byContradiction q47)
  calc
    _ = (f.tap (hot z i) (z.D - d.val)).fare ω := by
      rw [Motor.roll_eq_push,d.rank]
      exact (Reel.Reads_fare _ (x.glass_reads ω i h s _ (by
        (suffices q0 : ∀ (capture : ℝ), OfNat.ofNat (nat_lit 0) ≤ capture → ∀ (capture_1 : Frame) (i : capture_1.K.V) (capture_2 : Shape capture_1.g) (x : Bundle (Catalog.tokens capture_1.C) capture_2), Eq (α := Mold capture_1
           (some i) capture_2) (Kiln.glass x (some i) (Test.exact (HSub.hSub (β := ℝ) (hurdle capture_1 (some i)) (DFunLike.coe (β := fun (x : ℝ) => ℝ) (δ (some i)) capture : ℝ)) _root_.id)) (Kiln.glass x (some i) (Tape.t (α := Catalog.Sym
           (Catalog.tokens capture_1.C)) (Tape.tap (α := Catalog.Sym (Catalog.tokens capture_1.C)) (Bundle.ctx x) (capture_1.depth - capture) (X := Shot.Dest (X := (Bundle.ctx x).Ω (α := Catalog.Sym
           (Catalog.tokens capture_1.C))) { Dest := Shape.Label capture_2, fn := DFunLike.coe (F := Shape.Label capture_2 →+ Shape.Label capture_2) (β := fun (x : Shape.Label capture_2) => Shape.Label capture_2) (liftHom LinearMap.id) })
           (Shot.fn { Dest := Shape.Label capture_2, fn := DFunLike.coe (F := Shape.Label capture_2 →+ Shape.Label capture_2) (β := fun (x : Shape.Label capture_2) => Shape.Label capture_2) (liftHom LinearMap.id) })))) ∧ Tape.s
           (α := Catalog.Sym (Catalog.tokens capture_1.C)) (P := Clock.ports capture_1.K (some i)) (Tape.tap (α := Catalog.Sym (Catalog.tokens capture_1.C)) (Bundle.ctx x) (capture_1.depth - capture) (X := Shot.Dest (X := (Bundle.ctx x).Ω
           (α := Catalog.Sym (Catalog.tokens capture_1.C))) { Dest := Shape.Label capture_2, fn := DFunLike.coe (F := Shape.Label capture_2 →+ Shape.Label capture_2) (β := fun (x : Shape.Label capture_2) => Shape.Label capture_2)
                                                                (liftHom LinearMap.id) : Shot ((Bundle.ctx x).Ω (α := Catalog.Sym (Catalog.tokens capture_1.C))) })
           (Shot.fn { Dest := Shape.Label capture_2, fn := DFunLike.coe (F := Shape.Label capture_2 →+ Shape.Label capture_2) (β := fun (x : Shape.Label capture_2) => Shape.Label capture_2) (liftHom LinearMap.id) : Shot ((Bundle.ctx x).Ω
           (α := Catalog.Sym (Catalog.tokens capture_1.C))) })) = OfNat.ofNat (nat_lit 0) ∧ Test.Bounded (P := Clock.ports capture_1.K (some i)) (Tape.t (α := Catalog.Sym (Catalog.tokens capture_1.C)) (Tape.tap (α := Catalog.Sym
           (Catalog.tokens capture_1.C)) (Bundle.ctx x) (capture_1.depth - capture) (X := Shot.Dest (X := (Bundle.ctx x).Ω (α := Catalog.Sym
           (Catalog.tokens capture_1.C))) { Dest := Shape.Label capture_2, fn := DFunLike.coe (F := Shape.Label capture_2 →+ Shape.Label capture_2) (β := fun (x : Shape.Label capture_2) => Shape.Label capture_2) (liftHom LinearMap.id) })
           (Shot.fn { Dest := Shape.Label capture_2, fn := DFunLike.coe (F := Shape.Label capture_2 →+ Shape.Label capture_2) (β := fun (x : Shape.Label capture_2) => Shape.Label capture_2) (liftHom LinearMap.id) }))) capture_1.depth from
           (by
            set_option backward.isDefEq.respectTransparency false in
            let q27 := hot z i
            let q37 := Input.D z - d.val
            have q41 := @instSubHy._proof_1 ℝ Real.instSub (Input.D z) d.val
            have q69 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q67 := (fun
              (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 d.val q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d.val _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :);
              have q65 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q7.run i)) => have q63 := (fun (q9 : ShelfModel.Sample → Frame) (q10 : Rep q7.stage z.f q9) => have q61 := (fun (q11 : Reidx q7.stage)
              (q12 : (i : ShelfModel.Sample) → (q9 (q11.run i)).K.V) (q13 : Rep q11.stage i q12) => have q59 := (fun (q14 : Reidx q11.stage) (q15 : (i : ShelfModel.Sample) → Shape (q9 (q11.run (q14.run i))).g)
              (q16 : Rep q14.stage a.val q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q9 (q11.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx
              (Rep.reidx q10 q11) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q15 q17 q16 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
              (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q18 :); have q58 := (fun (q20 : Reidx q14.stage) (q21 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q9 (q11.run (q14.run (q20.run i)))).C) (q15 (q20.run i)))
              (q22 : Rep q20.stage x q21) => have q23 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q11) q14) q20 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q9 (q11.run (q14.run (q20.run i))))
              (@Transfer.Prog.models_empty q20.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K.V) (Input.loc z) _ i _ (fun i => q12 (q14.run (q20.run i))) q24 (@Rep.reidx _ _ _ i _
              (@Rep.reidx _ _ _ i q12 q13 q14) q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (Input.shapes z) _ a.val _ (fun i => q15 (q20.run i)) q25 (Rep.reidx q16 q20) :);
              have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (hot._proof_1 z i) _ q25 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q15 (q20.run i)) q24 (Rep.reidx q16 q20) :);
              have q30 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ q21 q29 q22 :); have q31 := (@Transfer.Prog.models_push q20.stage
              ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Option ρ.1.1.2.K.V) (modes z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
              (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
              (fixed Frame) Transfer.Prog.empty z.f) a.val) x) q27 (fun i => ⟨⟨⟨PUnit.unit, q9 (q11.run (q14.run (q20.run i)))⟩, q15 (q20.run i)⟩, q21 i⟩) (fun i => some (q12 (q14.run (q20.run i)))) q30 q28 :); have q32 := (Rep.reidx
              (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q11) q14) q20 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d.val _ (fun i => q2 (q7.run (q11.run (q14.run (q20.run i))))) q31 q32 :);
              have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@after._proof_1 z a x q27 d.val) _ q33 :); have q35 := (@Transfer.Prog.models_push q20.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Mold ρ.1.1.2
              (some ρ.1.2) ρ.2) (scenes q27 a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × ρ.2.K.V) (fun ρ => Shape ρ.1.2.g) (Input.shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => ρ.2.K.V) (Input.loc z)
              (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) i) a.val) (after x q27 d.val) (fun i => ⟨⟨⟨PUnit.unit, q9 (q11.run (q14.run (q20.run i)))⟩, q12 (q14.run (q20.run i))⟩, q15 (q20.run i)⟩)
              (fun i => Kiln.glass (q21 i) (some (q12 (q14.run (q20.run i)))) (Test.exact (hurdle (q9 (q11.run (q14.run (q20.run i)))) (some (q12 (q14.run (q20.run i)))) - DFunLike.coe (δ (some (q12 (q14.run (q20.run i))))) (q2 (q7.run
              (q11.run (q14.run (q20.run i)))))) _root_.id)) q26 q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.1.2.C) ρ.1.2) (batches a) _ x _ q21 q35 q22 :);
              have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ q30 :); have q39 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
              (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q27 (fun i => ⟨PUnit.unit, q9 (q11.run (q14.run (q20.run i)))⟩) (fun i => some (q12 (q14.run (q20.run i)))) q24 q28 :);
              have q40 := (@Transfer.Prog.models_push q20.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
              Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q27) (stage x) (fun i => ⟨⟨PUnit.unit, q9 (q11.run (q14.run (q20.run i)))⟩, some (q12 (q14.run (q20.run i)))⟩)
              (fun i => Bundle.ctx (q21 i)) q39 q38 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.D._proof_1 z) _ q24 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Input.D z) _ (fun i => (q9 (q11.run
              (q14.run (q20.run i)))).depth) (@Transfer.Prog.models_empty q20.stage) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d.val _ (fun i => q2 (q7.run (q11.run (q14.run (q20.run i))))) q43 q32 :);
              have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q37 _ (fun i => (q9 (q11.run (q14.run (q20.run i)))).depth - q2 (q7.run (q11.run (q14.run (q20.run i))))) q40 (Transfer.Prog.rep_read _ _ _ _ _ q41 _ q44) :);
              have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_1 z a) _ q29 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) (Input.shapes z) _ a.val _ (fun i => q15 (q20.run i)) q30
              (Rep.reidx q16 q20) :); have q48 := (@Transfer.Prog.models_push q20.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.1.2 ρ.2)
              (Input.Map z a a) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Shape ρ.1.1.2.g) (Input.shapes z) (Transfer.Prog.push
              ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z)
              (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) x) a.val) (Knobs.id a) (fun i => ⟨⟨⟨⟨PUnit.unit, q9 (q11.run (q14.run (q20.run i)))⟩, q15 (q20.run i)⟩, q21 i⟩, q15 (q20.run i)⟩)
              (fun i => LinearMap.id) q47 q46 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@scan._proof_1 z a x a (Knobs.id a)) _ q48 :); have q50 := (@Transfer.Prog.models_push q20.stage
              ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) (scans (stage x)) (Transfer.Prog.push
              ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym
              (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q27)
              (stage x)) q37) f (fun i => ⟨⟨⟨⟨PUnit.unit, q9 (q11.run (q14.run (q20.run i)))⟩, some (q12 (q14.run (q20.run i)))⟩, Bundle.ctx (q21 i)⟩, (q9 (q11.run (q14.run (q20.run i)))).depth - q2 (q7.run (q11.run (q14.run
              (q20.run i))))⟩) (fun i => { Dest := Shape.Label (q15 (q20.run i)), fn := DFunLike.coe (liftHom LinearMap.id) }) q45 q49 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@Scan.tap._proof_1 z (stage x) f q27 q37) _ q50 :);
              have q52 := (@Transfer.Prog.models_push q20.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × ρ.2.K.V) × Shape ρ.1.2.g) × Mold ρ.1.1.2 (some ρ.1.2) ρ.2) × Bundle (Catalog.tokens ρ.1.1.1.2.C) ρ.1.2) (fun ρ => Tape
              (Bundle.ctx ρ.2) (Clock.ports ρ.1.1.1.1.2.K (some ρ.1.1.1.2))) (tapes (stage x) q27) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × ρ.2.K.V) × Shape ρ.1.2.g) × Mold ρ.1.1.2 (some ρ.1.2) ρ.2) (fun ρ => Bundle
              (Catalog.tokens ρ.1.1.1.2.C) ρ.1.2) (batches a) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Mold ρ.1.1.2 (some ρ.1.2) ρ.2) (scenes q27 a) (Transfer.Prog.push
              ((ρ : (_ : PUnit.{1}) × Frame) × ρ.2.K.V) (fun ρ => Shape ρ.1.2.g) (Input.shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => ρ.2.K.V) (Input.loc z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
              (fixed Frame) Transfer.Prog.empty z.f) i) a.val) (after x q27 d.val)) x) (Scan.tap f q27 q37) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q9 (q11.run (q14.run (q20.run i)))⟩, q12 (q14.run (q20.run i))⟩, q15 (q20.run i)⟩, Kiln.glass (q21 i)
              (some (q12 (q14.run (q20.run i)))) (Test.exact (hurdle (q9 (q11.run (q14.run (q20.run i)))) (some (q12 (q14.run (q20.run i)))) - DFunLike.coe (δ (some (q12 (q14.run (q20.run i))))) (q2 (q7.run (q11.run (q14.run
              (q20.run i)))))) _root_.id)⟩, q21 i⟩) (fun (i : ShelfModel.Sample) => Tape.tap (α := Catalog.Sym (Catalog.tokens (q9 (q11.run (q14.run (q20.run i)))).C)) (Bundle.ctx (q21 i)) ((q9 (q11.run (q14.run (q20.run i)))).depth - q2
              (q7.run (q11.run (q14.run (q20.run i))))) (X := Shot.Dest (X := (Bundle.ctx (q21 i)).Ω (α := Catalog.Sym (Catalog.tokens (q9 (q11.run (q14.run
              (q20.run i)))).C))) { Dest := Shape.Label (g := (q9 (q11.run (q14.run (q20.run i)))).g) (q15 (q20.run i)), fn := DFunLike.coe (F := Shape.Label (g := (q9 (q11.run (q14.run (q20.run i)))).g) (q15 (q20.run i)) →+ Shape.Label
                                      (g := (q9 (q11.run (q14.run (q20.run i)))).g) (q15 (q20.run i))) (β := fun (x : Shape.Label (g := (q9 (q11.run (q14.run (q20.run i)))).g) (q15 (q20.run i))) => Shape.Label (g := (q9 (q11.run (q14.run
                                      (q20.run i)))).g) (q15 (q20.run i))) (liftHom LinearMap.id) })
              (Shot.fn { Dest := Shape.Label (g := (q9 (q11.run (q14.run (q20.run i)))).g) (q15 (q20.run i)), fn := DFunLike.coe (F := Shape.Label (g := (q9 (q11.run (q14.run (q20.run i)))).g) (q15 (q20.run i)) →+ Shape.Label (g := (q9
                           (q11.run (q14.run (q20.run i)))).g) (q15 (q20.run i))) (β := fun (x : Shape.Label (g := (q9 (q11.run (q14.run (q20.run i)))).g) (q15 (q20.run i))) => Shape.Label (g := (q9 (q11.run (q14.run (q20.run i)))).g) (q15
                           (q20.run i))) (liftHom LinearMap.id) })) q36 q51 :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.1.2 = Kiln.glass ρ.1.2
              (some ρ.1.1.1.1.2) ρ.2.t ∧ ρ.2.s = 0 ∧ Test.Bounded ρ.2.t ρ.1.1.1.1.1.2.depth) _ _ q52 :); have q56 := (fun (q54 : ShelfModel.Sample) => q0 _ (q8 (q11.run (q14.run (q20.run q54)))) (q9 (q11.run (q14.run (q20.run q54)))) (q12
              (q14.run (q20.run q54))) (q15 (q20.run q54)) (q21 q54) :); (Transfer.doneBase q20.stage _ (Transfer.finish _ _ q53 q56) :) :); (Transfer.discharge _ _ (batches a) _ _ q19 q58 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _
              (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f q9 q10 q11))) q59 :) :); (Transfer.discharge _ _ (Input.loc z) _ _
              (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ q9 (@Transfer.Prog.models_empty _) q10)) q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage
              (Type 2) Frame) q63 :) :); (Transfer.dischargeProof _ _ _ (@Tick.nonneg z.G d) _ q6 q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q67 :)
            exact Transfer.doneClose _ _ q69); clear x i pane_roll h f s; intro capture nn capture i capture x)
        exact ⟨rfl,rfl, Test.bounded_exact.mpr (sub_le_self _ nn)⟩))).symm
    _ = _ := by
      rw [f.step_like ω h (by (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g) (x : Bundle (Catalog.tokens capture.C) capture_1), Function.Injective (α := (Bundle.ctx x).Ω (α := Catalog.Sym (Catalog.tokens capture.C)))
                                 (β := Shot.Dest (X := (Bundle.ctx x).Ω (α := Catalog.Sym (Catalog.tokens capture.C))) { Dest := Shape.Label capture_1, fn := DFunLike.coe (F := Shape.Label capture_1 →+ Shape.Label capture_1) (β := fun
                                                                                                                           (x : Shape.Label capture_1) => Shape.Label capture_1) (liftHom LinearMap.id) })
                                 (Shot.fn { Dest := Shape.Label capture_1, fn := DFunLike.coe (F := Shape.Label capture_1 →+ Shape.Label capture_1) (β := fun (x : Shape.Label capture_1) => Shape.Label capture_1)
                                              (liftHom LinearMap.id) }) from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  let q15 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f
                                  have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q30 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
                                    (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                    have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q8 :);
                                    have q29 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q10.run i))).C) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) =>
                                    have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
                                    have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ q11 (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q13
                                    (@Rep.reidx _ _ _ a.val q5 q6 q10)) q12) :); have q16 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) q15 (stage x)
                                    (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run i))⟩) (fun i => Bundle.ctx (q11 i)) q13 q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5
                                    (q10.run i)) q13 (@Rep.reidx _ _ _ a.val q5 q6 q10) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ q11 q17 q12 :);
                                    have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run i)) q18 (Rep.reidx q6 q10) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
                                    (Input.knobs._proof_1 z a) _ q17 :); have q21 := (@Transfer.Prog.models_push q10.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × Shape ρ.1.1.2.g)
                                    (fun ρ => Shape.Hom ρ.1.1.2 ρ.2) (Input.Map z a a) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Shape ρ.1.1.2.g) (Input.shapes z)
                                    (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g)
                                    (Input.shapes z) q15 a.val) x) a.val) (Knobs.id a) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run i))⟩, q5 (q10.run i)⟩, q11 i⟩, q5 (q10.run i)⟩) (fun i => LinearMap.id) q19 q20 :);
                                    have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@scan._proof_1 z a x a (Knobs.id a)) _ q21 :); have q23 := (@Transfer.Prog.models_push q10.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
                                    (Catalog.tokens ρ.2.C))) (fun ρ => Shot ρ.2.Ω) (scans (stage x)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) q15 (stage x)) f (fun i =>
                                    ⟨⟨PUnit.unit, q2 (q4.run (q10.run i))⟩, Bundle.ctx (q11 i)⟩) (fun i => { Dest := Shape.Label (q5 (q10.run i)), fn := DFunLike.coe (liftHom LinearMap.id) }) q16 q22 :);
                                    have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => Function.Injective ρ.2.fn) _ _ q23 :); have q27 := (fun (q25 : ShelfModel.Sample) => q0 (q2 (q4.run (q10.run q25))) (q5 (q10.run q25)) (q11 q25) :);
                                    (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q24 q27) :) :); (Transfer.discharge _ _ (batches a) _ _ q9 q29 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _
                                    (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q30 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q32 :)
                                  exact Transfer.doneClose _ _ q34); clear x pane_roll h f s; intro capture capture x); exact fun _ _ => _root_.id) _ (mD.sub d.mod),
        Scale.res_max (mD.sub d.mod) z.G.mod_zero, Scale.res_sub mD d.mod,Scale.res_zero]

variable {r : z.Voices a}

set_option maxHeartbeats 4000000 in
def torch (t : z.Cmd r) : Reel x.stage (hot z i) :=
  Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) × (delta% (delta% (delta% ρ.1).1).2).K.V) × Voice
    (delta% (delta% (delta% ρ.1).1).2)) × Frame.Cmd (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% ρ.2)) (fun ρ => Tape (Bundle.ctx (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (Clock.ports
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).K (some (delta% (delta% (delta% ρ.1).1).2)))) (fun ρ => { s := 0, t := Kiln.melted (delta% (delta% ρ.1).2) (delta% ρ.2) (delta% (delta% (delta% ρ.1).1).2) 0 })
    (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) × (delta% (delta% (delta% ρ.1).1).2).K.V) × Voice
    (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Frame.Cmd (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% ρ.2)) (Input.Cmd z r) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle
    (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) × (delta% (delta% (delta% ρ.1).1).2).K.V) (fun ρ => Voice (delta% (delta% (delta% ρ.1).1).2)) (Input.Voices z a) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape
    (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2).K.V) (Input.loc z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ =>
    Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
    (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) x) i) r) t) (tapes (stage x) (hot z i)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q38 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f
       have q55 := fun (q1 : ShelfModel.Stage) => have q53 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q51 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
         (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q8 :); have q49 := (fun (q10 : Reidx q4.stage)
         (q11 : (i : ShelfModel.Sample) → Voice (q5 (q10.run i))) (q12 : Rep q10.stage r q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i)))
         (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run i)) q13
         (@Rep.reidx _ _ _ a.val q5 q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Input.Voices z a) _ r _ q11 q14 q12 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q15 :);
         have q47 := (fun (q17 : Reidx q10.stage) (q18 : (i : ShelfModel.Sample) → Frame.Cmd (q2 (q4.run (q10.run (q17.run i)))) (q11 (q17.run i))) (q19 : Rep q17.stage t q18) => have q45 := (fun (q20 : Reidx q17.stage)
         (q21 : (i : ShelfModel.Sample) → (q2 (q4.run (q10.run (q17.run (q20.run i))))).K.V) (q22 : Rep q20.stage i q21) => have q23 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) q20 :);
         have q24 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q17.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q23 :); have q25 := (Rep.reidx (@Rep.reidx _ _ _ a.val _
         (@Rep.reidx _ _ _ a.val q5 q6 q10) q17) q20 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run (q17.run (q20.run i)))) q24 q25 :);
         have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q26 :); have q44 := (fun (q28 : Reidx q20.stage) (q29 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q10.run (q17.run
         (q20.run (q28.run i)))))).C) (q5 (q10.run (q17.run (q20.run (q28.run i)))))) (q30 : Rep q28.stage x q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q17.run
         (q20.run (q28.run i)))))) (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx _ _ _ z.f _ q23 q28) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run (q17.run
         (q20.run (q28.run i))))) q31 (Rep.reidx q25 q28) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ q29 q32 q30 :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
         ρ.1.1.2.K.V) (Input.loc z) _ i _ (fun i => q21 (q28.run i)) q33 (@Rep.reidx _ _ _ i q21 q22 q28) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.1.2) (Input.Voices z a) _ r _ (fun i => q11 (q17.run (q20.run
         (q28.run i)))) q34 (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q11 q12 q17) q20) q28) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.1.1.2 ρ.2) (Input.Cmd z r) _ t _ (fun i => q18
         (q20.run (q28.run i))) q35 (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t q18 q19 q20) q28) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ q33 :); have q39 := (@Transfer.Prog.models_push q28.stage
         ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) q38 (stage x) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q17.run (q20.run (q28.run i)))))⟩) (fun i => Bundle.ctx (q29 i)) q31 q37 :);
         have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (hot._proof_1 z i) _ (@Transfer.Prog.models_push _ _ _ _ q38 i _ _ q31 (@Rep.reidx _ _ _ i q21 q22 q28)) :); have q41 := (@Transfer.Prog.models_push q28.stage
         ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) q38
         (stage x)) (hot z i) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q10.run (q17.run (q20.run (q28.run i)))))⟩, Bundle.ctx (q29 i)⟩) (fun i => some (q21 (q28.run i))) q39 q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2
         (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q41 :); have q43 := (@Transfer.Prog.fits q28.stage ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
         (Catalog.tokens ρ.1.2.C) ρ.2) × ρ.1.1.2.K.V) × Voice ρ.1.1.2) × Frame.Cmd ρ.1.1.1.1.2 ρ.2) (fun ρ => Tape (Bundle.ctx ρ.1.1.1.2) (Clock.ports ρ.1.1.1.1.1.2.K (some ρ.1.1.2))) (fun ρ =>
         { s := 0, t := Kiln.melted ρ.1.2 ρ.2 ρ.1.1.2 0 }) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × ρ.1.1.2.K.V) × Voice ρ.1.1.2) (fun ρ =>
         Frame.Cmd ρ.1.1.1.1.2 ρ.2) (Input.Cmd z r) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × ρ.1.1.2.K.V) (fun ρ => Voice ρ.1.1.2) (Input.Voices z a)
         (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => ρ.1.1.2.K.V) (Input.loc z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
         (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes z) q38 a.val) x) i) r) t) (tapes (stage x) (hot z i)) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run
         (q17.run (q20.run (q28.run i)))))⟩, q5 (q10.run (q17.run (q20.run (q28.run i))))⟩, q29 i⟩, q21 (q28.run i)⟩, q11 (q17.run (q20.run (q28.run i)))⟩, q18 (q20.run (q28.run i))⟩) q36 q42 :); (Transfer.doneBase q28.stage _ q43 :) :);
         (Transfer.discharge _ _ (batches a) _ _ q27 q44 :) :); (Transfer.discharge _ _ (Input.loc z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
         (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q4) q10) q17))) q45 :) :); (Transfer.discharge _ _ (Input.Cmd z r) _ _ q16 q47 :) :); (Transfer.discharge _ _ (Input.Voices z a) _ _ q9 q49 :) :); (Transfer.discharge _ _
         (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q51 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q53 :)
       exact Transfer.doneClose _ _ q55))

variable {t : z.Cmd r}

set_option maxHeartbeats 4000000 in
/-- Colength by command price. -/
theorem molten_reads (h : x.Clear r) (ht : z.Valid t) :
    Reads z ω (x.torch i t).reader
      ((x.pane ω (hot z i) h.1).dim - (x.molten ω i h.sings t ht).dim) := by
  apply x.glass_reads ω i h.1 (x.depicts_smelt _ _ h.sings ht).shows
  (suffices q0 : ∀ (F : Frame), ∀ (capture : Shape F.g), ∀ {x12 : Voice capture}, ∀ {x13 : Frame.Cmd F x12}, (Frame.Valid F x13) → ∀ (x15 : F.K.V), ∀ (x16 : Bundle (Catalog.tokens F.C) capture), @And (@Eq (Mold F (some x15) capture)
     (Kiln.glass x16 (some x15) (Kiln.melted x12 x13 x15 0)) (@Kiln.glass F capture x16 (some x15) (@Tape.t (Catalog.Slot (Catalog.tokens F.C)) (Catalog.Sym (Catalog.tokens F.C)) (Bundle.ctx x16) (Clock.ports F.K (some x15))
     ({ s := 0, t := Kiln.melted x12 x13 x15 0 })))) (@And (@Eq ((Bundle.ctx x16).I → ℝ) (@Tape.s (Catalog.Slot (Catalog.tokens F.C)) (Catalog.Sym (Catalog.tokens F.C)) (Bundle.ctx x16) (Clock.ports F.K (some x15))
     ({ s := 0, t := Kiln.melted x12 x13 x15 0 })) 0) (@Test.Bounded (Clock.ports F.K (some x15)) ((Bundle.ctx x16).Ω) (@Tape.t (Catalog.Slot (Catalog.tokens F.C)) (Catalog.Sym (Catalog.tokens F.C)) (Bundle.ctx x16) (Clock.ports F.K
     (some x15)) ({ s := 0, t := Kiln.melted x12 x13 x15 0 })) F.depth)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Frame
      let q10 := Input.shapes z
      let q17 := Input.Voices z a
      let q25 := Input.Cmd z r
      let q45 := batches a
      let q55 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f
      let q56 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × ρ.2.K.V) (fun ρ => Shape ρ.1.2.g) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => ρ.2.K.V) (Input.loc z) q55 i) a.val
      have q111 := fun (q59 : ShelfModel.Stage) => have q109 := (fun (q60 : ShelfModel.Sample → Frame) (q61 : Rep q59 z.f q60) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ q60
        (@Transfer.Prog.models_empty q59) q61 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q62 :); have q108 := (fun (q64 : Reidx q59) (q65 : (i : ShelfModel.Sample) → Shape (q60 (q64.run i)).g)
        (q66 : Rep q64.stage a.val q65) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q60 (q64.run i)) (@Transfer.Prog.models_empty q64.stage) (Rep.reidx q61 q64) :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ q65 q67 q66 :); have q69 := (@Transfer.Prog.rep_readType q64.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Voice ρ.2) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10 q55 a.val) (fun i => ⟨⟨PUnit.unit, q60 (q64.run i)⟩, q65 i⟩) q68 :); have q107 := (fun (q70 : Reidx q64.stage) (q71 : (i : ShelfModel.Sample) → Voice (q65 (q70.run i)))
        (q72 : Rep q70.stage r q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q60 (q64.run (q70.run i))) (@Transfer.Prog.models_empty q70.stage) (Rep.reidx (Rep.reidx q61 q64) q70) :);
        have q74 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q65 (q70.run i)) q73 (@Rep.reidx _ q10 _ a.val q65 q66 q70) :); have q75 := (Transfer.Prog.models_push _ (fun ρ =>
        Voice ρ.2) q17 _ r _ q71 q74 q72 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q75 :); have q106 := (fun (q77 : Reidx q70.stage) (q78 : (i : ShelfModel.Sample) → Frame.Cmd (q60 (q64.run (q70.run
        (q77.run i)))) (q71 (q77.run i))) (q79 : Rep q77.stage t q78) => have q83 := (Rep.reidx (Rep.reidx (Rep.reidx q61 q64) q70) q77 :); have q104 := (fun (q80 : Reidx q77.stage) (q81 : (i : ShelfModel.Sample) → (q60 (q64.run (q70.run
        (q77.run (q80.run i))))).K.V) (q82 : Rep q80.stage i q81) => have q84 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q60 (q64.run (q70.run (q77.run (q80.run i))))) (@Transfer.Prog.models_empty q80.stage)
        (Rep.reidx q83 q80) :); have q85 := (Rep.reidx (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val q65 q66 q70) q77) q80 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q65 (q70.run
        (q77.run (q80.run i)))) q84 q85 :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q86 :); have q103 := (fun (q88 : Reidx q80.stage) (q89 : (i : ShelfModel.Sample) → Bundle
        (Catalog.tokens (q60 (q64.run (q70.run (q77.run (q80.run (q88.run i)))))).C) (q65 (q70.run (q77.run (q80.run (q88.run i)))))) (q90 : Rep q88.stage x q89) => have q91 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _
        (fun i => q60 (q64.run (q70.run (q77.run (q80.run (q88.run i)))))) (@Transfer.Prog.models_empty q88.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx q83 q80) q88) :); have q92 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.2.g) q10 _ a.val _ (fun i => q65 (q70.run (q77.run (q80.run (q88.run i))))) q91 (Rep.reidx q85 q88) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q45 _ x _ q89 q92 q90 :);
        have q94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K.V) (Input.loc z) _ i _ (fun i => q81 (q88.run i)) q93 (@Rep.reidx _ _ _ i q81 q82 q88) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.1.2) q17 _ r _
        (fun i => q71 (q77.run (q80.run (q88.run i)))) q94 (@Rep.reidx _ q17 _ r _ (@Rep.reidx _ q17 _ r _ (@Rep.reidx _ q17 _ r q71 q72 q77) q80) q88) :); have q96 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame.Cmd ρ.1.1.1.1.2 ρ.2) q25 _ t _ (fun i => q78 (q80.run (q88.run i))) q95 (@Rep.reidx _ q25 _ t _ (@Rep.reidx _ q25 _ t q78 q79 q80) q88) :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (@stage._proof_1 z a x) _ q93 :);
        have q98 := (@Transfer.Prog.models_push q88.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) q55 (stage x) (fun i => ⟨PUnit.unit, q60 (q64.run (q70.run (q77.run (q80.run
        (q88.run i)))))⟩) (fun i => Bundle.ctx (q89 i)) q91 q97 :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (hot._proof_1 z i) _ (@Transfer.Prog.models_push _ _ _ _ q55 i _ _ q91 (@Rep.reidx _ _ _ i q81 q82 q88)) :);
        have q100 := (@Transfer.Prog.models_push q88.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx
        (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) q55 (stage x)) (hot z i) (fun i => ⟨⟨PUnit.unit, q60 (q64.run (q70.run (q77.run (q80.run (q88.run i)))))⟩, Bundle.ctx (q89 i)⟩) (fun i => some (q81 (q88.run i))) q98 q99 :);
        have q101 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q100 :); have q102 := (@Transfer.Prog.fits q88.stage ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) × ρ.1.1.2.K.V) × Voice ρ.1.1.2) × Frame.Cmd ρ.1.1.1.1.2 ρ.2) (fun ρ => Tape (Bundle.ctx ρ.1.1.1.2) (Clock.ports ρ.1.1.1.1.1.2.K (some ρ.1.1.2))) (fun ρ =>
        { s := 0, t := Kiln.melted ρ.1.2 ρ.2 ρ.1.1.2 0 }) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × ρ.1.1.2.K.V) × Voice ρ.1.1.2) (fun ρ =>
        Frame.Cmd ρ.1.1.1.1.2 ρ.2) q25 (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × ρ.1.1.2.K.V) (fun ρ => Voice ρ.1.1.2) q17 (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => ρ.1.1.2.K.V) (Input.loc z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) q45 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10 q55 a.val) x) i) r) t) (tapes (stage x) (hot z i)) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q60 (q64.run (q70.run (q77.run (q80.run
        (q88.run i)))))⟩, q65 (q70.run (q77.run (q80.run (q88.run i))))⟩, q89 i⟩, q81 (q88.run i)⟩, q71 (q77.run (q80.run (q88.run i)))⟩, q78 (q80.run (q88.run i))⟩) q96 q101 :); (Transfer.doneBase q88.stage _ q102 :) :);
        (Transfer.discharge _ _ q45 _ _ q87 q103 :) :); (Transfer.discharge _ _ (Input.loc z) _ _ (@Transfer.Prog.rep_readType _ _ _ q55 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx q61 q64) q70) q77))) q104 :) :); (Transfer.discharge _ _ q25 _ _ q76 q106 :) :); (Transfer.discharge _ _ q17 _ _ q69 q107 :) :); (Transfer.discharge _ _ q10 _ _ q63 q108 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 (Type 2) Frame) q109 :)
      have q131 := fun (q1 : ShelfModel.Stage) => have q129 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q127 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q125 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q7.run i))).g) (q9 : Rep q7.stage a.val q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run
        (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Voice ρ.2) _ _ q12 :); have q124 := (fun (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → Voice (q8 (q14.run i))) (q16 : Rep q14.stage r q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i =>
        q2 (q5.run (q7.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8
        (q14.run i)) q18 (@Rep.reidx _ q10 _ a.val q8 q9 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q17 _ r _ q15 q19 q16 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q20 :);
        have q123 := (fun (q22 : Reidx q14.stage) (q23 : (i : ShelfModel.Sample) → Frame.Cmd (q2 (q5.run (q7.run (q14.run (q22.run i))))) (q15 (q22.run i))) (q24 : Rep q22.stage t q23) => have q26 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q7) q14) q22 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q14.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q26 :); have q28 := (Rep.reidx
        (@Rep.reidx _ q10 _ a.val q8 q9 q14) q22 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q14.run (q22.run i))) q27 q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
        Voice ρ.2) q17 _ r _ (fun i => q15 (q22.run i)) q29 (Rep.reidx q16 q22) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) q25 _ t _ q23 q30 q24 :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Frame.Valid ρ.1.1.1.2 ρ.2) _ _ q31 :); have q122 := (fun (q33 : Reidx q22.stage) (q34 : ∀ (i : ShelfModel.Sample), Frame.Valid (q2 (q5.run (q7.run (q14.run (q22.run (q33.run i)))))) (q23 (q33.run i))) => have q120 := (fun
        (q35 : Reidx q33.stage) (q36 : (i : ShelfModel.Sample) → (q2 (q5.run (q7.run (q14.run (q22.run (q33.run (q35.run i))))))).K.V) (q37 : Rep q35.stage i q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _
        (fun i => q2 (q5.run (q7.run (q14.run (q22.run (q33.run (q35.run i))))))) (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q26 q33) q35) :); have q39 := (Rep.reidx
        (@Rep.reidx _ q10 _ a.val _ q28 q33) q35 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q14.run (q22.run (q33.run (q35.run i))))) q38 q39 :); have q41 := (Transfer.Prog.rep_readType _
        (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q40 :); have q119 := (fun (q42 : Reidx q35.stage) (q43 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q5.run (q7.run (q14.run (q22.run (q33.run (q35.run
        (q42.run i)))))))).C) (q8 (q14.run (q22.run (q33.run (q35.run (q42.run i))))))) (q44 : Rep q42.stage x q43) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q14.run (q22.run
        (q33.run (q35.run (q42.run i)))))))) (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q26 q33) q35) q42) :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2.K.V) (Input.loc z) _ i _ (fun i => q36 (q42.run i)) q46 (@Rep.reidx _ _ _ i q36 q37 q42) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ a.val _ (fun i => q8 (q14.run (q22.run (q33.run (q35.run
        (q42.run i)))))) q47 (@Rep.reidx _ q10 _ a.val _ q39 q42) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q14.run (q22.run (q33.run (q35.run (q42.run i)))))) q46
        (@Rep.reidx _ q10 _ a.val _ q39 q42) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q45 _ x _ q43 q49 q44 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K.V)
        (Input.loc z) _ i _ (fun i => q36 (q42.run i)) q50 (Rep.reidx q37 q42) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.1.2) q17 _ r _ (fun i => q15 (q22.run (q33.run (q35.run (q42.run i))))) q51
        (@Rep.reidx _ q17 _ r _ (@Rep.reidx _ q17 _ r _ (@Rep.reidx _ q17 _ r _ (Rep.reidx q16 q22) q33) q35) q42) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.1.1.2 ρ.2) q25 _ t _ (fun i => q23 (q33.run (q35.run
        (q42.run i)))) q52 (@Rep.reidx _ q25 _ t _ (@Rep.reidx _ q25 _ t _ (@Rep.reidx _ q25 _ t q23 q24 q33) q35) q42) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@charm._proof_1 z a x r t i) _ q53 :);
        have q57 := (@Transfer.Prog.models_push q42.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Mold ρ.1.1.2 (some ρ.1.2) ρ.2) (scenes (hot z i) a) q56 (charm x t i) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run
        (q7.run (q14.run (q22.run (q33.run (q35.run (q42.run i)))))))⟩, q36 (q42.run i)⟩, q8 (q14.run (q22.run (q33.run (q35.run (q42.run i)))))⟩) (fun i => Kiln.glass (q43 i) (some (q36 (q42.run i))) (Kiln.melted (q15 (q22.run (q33.run
        (q35.run (q42.run i))))) (q23 (q33.run (q35.run (q42.run i)))) (q36 (q42.run i)) 0)) q48 q54 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.1.2.C) ρ.1.2) q45 _ x _ q43 q57 q44 :);
        have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q111) _ q53 :); have q113 := (@Transfer.Prog.models_push q42.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × ρ.2.K.V) × Shape ρ.1.2.g) × Mold ρ.1.1.2
        (some ρ.1.2) ρ.2) × Bundle (Catalog.tokens ρ.1.1.1.2.C) ρ.1.2) (fun ρ => Tape (Bundle.ctx ρ.2) (Clock.ports ρ.1.1.1.1.2.K (some ρ.1.1.1.2))) (tapes (stage x) (hot z i)) (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × ρ.2.K.V) × Shape ρ.1.2.g) × Mold ρ.1.1.2 (some ρ.1.2) ρ.2) (fun ρ => Bundle (Catalog.tokens ρ.1.1.1.2.C) ρ.1.2) q45 (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Mold ρ.1.1.2 (some ρ.1.2) ρ.2) (scenes (hot z i) a) q56 (charm x t i)) x) (torch x i t) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run (q14.run (q22.run
        (q33.run (q35.run (q42.run i)))))))⟩, q36 (q42.run i)⟩, q8 (q14.run (q22.run (q33.run (q35.run (q42.run i)))))⟩, Kiln.glass (q43 i) (some (q36 (q42.run i))) (Kiln.melted (q15 (q22.run (q33.run (q35.run (q42.run i))))) (q23 (q33.run
        (q35.run (q42.run i)))) (q36 (q42.run i)) 0)⟩, q43 i⟩) (fun i => { s := 0, t := Kiln.melted (q15 (q22.run (q33.run (q35.run (q42.run i))))) (q23 (q33.run (q35.run (q42.run i)))) (q36 (q42.run i)) 0 }) q58 q112 :);
        have q114 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.1.2 = Kiln.glass ρ.1.2 (some ρ.1.1.1.1.2) ρ.2.t ∧ ρ.2.s = 0 ∧ Test.Bounded ρ.2.t ρ.1.1.1.1.1.2.depth) _ _ q113 :); have q117 := (fun (q115 : ShelfModel.Sample) => q0 _ _ (q34
        (q35.run (q42.run q115))) (q36 (q42.run q115)) (q43 q115) :); (Transfer.doneBase q42.stage _ (Transfer.finish _ _ q114 q117) :) :); (Transfer.discharge _ _ q45 _ _ q41 q119 :) :); (Transfer.discharge _ _ (Input.loc z) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _ q26 q33))) q120 :) :); (Transfer.dischargeProof _ _ _ ht _ q32 q122 :) :);
        (Transfer.discharge _ _ q25 _ _ q21 q123 :) :); (Transfer.discharge _ _ q17 _ _ q13 q124 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q125 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q127 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q129 :)
      exact Transfer.doneClose _ _ q131); clear x i r t molten_reads h ht; intro F capture r t ht i x)
  simp [Kiln.melted]
  simpa using (ht i).2.1.shift F.depth

theorem molten_sub (h : x.Clear r) (ht : z.Valid t) :
    x.molten ω i h.sings t ht ≤ x.pane ω (hot z i) h.1 := by
  simpa only [zone_rawPlan _ _ x h.1] using x.molten_le ω i h.sings ht

theorem molten_wait (h : x.Clear r) (ht : z.Valid t) (d : Tick z.G) :
    x.molten ω i h.sings _ (ht.waitCmd d.nonneg) =
      (x.pane ω (hot z i) h.1).rollPre (z.G.res d.val) (x.molten ω i h.sings t ht) := by
  rw [molten_pre,zone_rawPlan _ _ x h.1]

theorem molten_empty (h : x.Clear r) (ht : z.Valid t) (e : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × (delta% ρ.2).K.V) × Shape (delta% (delta% ρ.1).2).g) × Voice (delta% ρ.2)) × Frame.Cmd
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% ρ.2)) (fun ρ => (delta% ρ.2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) = 0) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × (delta% ρ.2).K.V) × Shape
  (delta% (delta% ρ.1).2).g) × Voice (delta% ρ.2)) (fun ρ => Frame.Cmd (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% ρ.2)) (Input.Cmd z r) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × (delta% ρ.2).K.V) × Shape
  (delta% (delta% ρ.1).2).g) (fun ρ => Voice (delta% ρ.2)) (Input.Voices z a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × (delta% ρ.2).K.V) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (Input.shapes z) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Frame) (fun ρ => (delta% ρ.2).K.V) (Input.loc z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) i) (delta% a.1)) r) t))) :
    x.molten ω i h.sings t ht = x.pane ω (hot z i) h.1 := by
  have s := (x.depicts_smelt ω i h.sings ht).shows
  have l : x.charm t i = x.scene (hot z i) := by
    (suffices q0 : ∀ (capture : Frame) (i : capture.K.V) (capture_1 : Shape capture.g) {r : Voice capture_1} {t : Frame.Cmd capture r}, t i = 0 → ∀ (x : Bundle (Catalog.tokens capture.C) capture_1), Kiln.glass x (some i)
       (Kiln.melted r t i 0) = Kiln.glass x (some i) 0 from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Frame
        let q11 := Input.shapes z
        have q68 := fun (q1 : ShelfModel.Stage) => have q66 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q64 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → (q2 (q5.run i)).K.V) (q7 : Rep q5.stage i q6) =>
          have q62 := (fun (q8 : Reidx q5.stage) (q9 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q8.run i))).g) (q10 : Rep q8.stage a.val q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run
          (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q5) q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_readType _
          (fun ρ => Voice ρ.2) _ _ q13 :); have q60 := (fun (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → Voice (q9 (q15.run i))) (q17 : Rep q15.stage r q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _
          (fun i => q2 (q5.run (q8.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q9
          (q15.run i)) q18 (@Rep.reidx _ q11 _ a.val q9 q10 q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Input.Voices z a) _ r _ q16 q19 q17 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Frame.Cmd ρ.1.1.2 ρ.2) _ _ q20 :); have q58 := (fun (q22 : Reidx q15.stage) (q23 : (i : ShelfModel.Sample) → Frame.Cmd (q2 (q5.run (q8.run (q15.run (q22.run i))))) (q16 (q22.run i))) (q24 : Rep q22.stage t q23) =>
          have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q15) q22 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q8.run (q15.run (q22.run i)))))
          (@Transfer.Prog.models_empty q22.stage) q25 :); have q27 := (Rep.reidx (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q6 q7 q8) q15) q22 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K.V) (Input.loc z) _ i _ (fun i => q6
          (q8.run (q15.run (q22.run i)))) q26 q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q11 _ a.val _ (fun i => q9 (q15.run (q22.run i))) q28 (@Rep.reidx _ q11 _ a.val _
          (@Rep.reidx _ q11 _ a.val q9 q10 q15) q22) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Input.Voices z a) _ r _ (fun i => q16 (q22.run i)) q29 (Rep.reidx q17 q22) :); have q31 := (Transfer.Prog.models_push _
          (fun ρ => Frame.Cmd ρ.1.1.1.2 ρ.2) (Input.Cmd z r) _ t _ q23 q30 q24 :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ρ.1.1.1.2 = 0) _ _ q31 :); have q57 := (fun (q33 : Reidx q22.stage)
          (q34 : ∀ (i : ShelfModel.Sample), q23 (q33.run i) (q6 (q8.run (q15.run (q22.run (q33.run i))))) = 0) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q8.run (q15.run (q22.run
          (q33.run i)))))) (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ q4 _ z.f _ q25 q33) :); have q36 := (Rep.reidx (@Rep.reidx _ q11 _ a.val _ (@Rep.reidx _ q11 _ a.val q9 q10 q15) q22) q33 :);
          have q37 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q9 (q15.run (q22.run (q33.run i)))) q35 q36 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q37 :); have q56 := (fun (q39 : Reidx q33.stage) (q40 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q5.run (q8.run (q15.run (q22.run (q33.run (q39.run i))))))).C) (q9 (q15.run (q22.run
          (q33.run (q39.run i)))))) (q41 : Rep q39.stage x q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q8.run (q15.run (q22.run (q33.run (q39.run i)))))))
          (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q25 q33) q39) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q9 (q15.run (q22.run (q33.run
          (q39.run i))))) q42 (Rep.reidx q36 q39) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ q40 q43 q41 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K.V)
          (Input.loc z) _ i _ (fun i => q6 (q8.run (q15.run (q22.run (q33.run (q39.run i)))))) q44 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _ q27 q33) q39) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.1.2)
          (Input.Voices z a) _ r _ (fun i => q16 (q22.run (q33.run (q39.run i)))) q45 (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _ (Rep.reidx q17 q22) q33) q39) :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
          Frame.Cmd ρ.1.1.1.1.2 ρ.2) (Input.Cmd z r) _ t _ (fun i => q23 (q33.run (q39.run i))) q46 (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t q23 q24 q33) q39) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _
          (@charm._proof_1 z a x r t i) _ q47 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (hot._proof_1 z i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q42 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _ q27 q33) q39)) :);
          have q50 := (@Transfer.Prog.models_push q39.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Option ρ.1.1.2.K.V) (modes z) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q11 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Frame) q4 Transfer.Prog.empty z.f) a.val) x) (hot z i) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q8.run (q15.run (q22.run (q33.run (q39.run i))))))⟩, q9 (q15.run (q22.run (q33.run (q39.run i))))⟩, q40 i⟩) (fun i => some (q6 (q8.run
          (q15.run (q22.run (q33.run (q39.run i))))))) q44 q49 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@scene._proof_1 z a x (hot z i)) _ q50 :); have q52 := (Transfer.tr_eq _ _ (charm x t i) (scene x (hot z i)) _ _ q48 q51 :);
          have q54 := (fun (q53 : ShelfModel.Sample) => q0 _ _ _ (q34 (q39.run q53)) (q40 q53) :); (Transfer.doneBase q39.stage _ (Transfer.finish _ _ q52 q54) :) :); (Transfer.discharge _ _ (batches a) _ _ q38 q56 :) :);
          (Transfer.dischargeProof _ _ _ e _ q32 q57 :) :); (Transfer.discharge _ _ (Input.Cmd z r) _ _ q21 q58 :) :); (Transfer.discharge _ _ (Input.Voices z a) _ _ q14 q60 :) :); (Transfer.discharge _ _ q11 _ _
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q62 :) :); (Transfer.discharge _ _ (Input.loc z) _ _
          (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q66 :)
        exact Transfer.doneClose _ _ q68); clear x i r t molten_empty h ht e s; intro capture i capture r t e x); simp [Kiln.melted,e]
  rw [l] at s; exact s.eq (x.shows _ _ h.1)

set_option maxHeartbeats 4000000 in
/-- Tap gives kernel (same depiction). -/
theorem molten_exact (h : x.Clear r) (ht : z.Valid t) (f : z.sig.Arr a b)
    (e : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × (delta% ρ.2).K.V) × Shape (delta% (delta% ρ.1).2).g) × Voice (delta% ρ.2)) × Frame.Cmd (delta% (delta% (delta% (delta% ρ.1).1).1).2)
      (delta% ρ.2)) × Shape (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).g) × Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% ρ.2)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2)
      (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) = Frame.tap (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% ρ.2)
      (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × (delta% ρ.2).K.V) × Shape (delta% (delta% ρ.1).2).g) × Voice (delta% ρ.2)) × Frame.Cmd
      (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% ρ.2)) × Shape (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).g) (fun ρ => Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% ρ.2)) (Input.Map z a b)
      (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × (delta% ρ.2).K.V) × Shape (delta% (delta% ρ.1).2).g) × Voice (delta% ρ.2)) × Frame.Cmd (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% ρ.2)) (fun ρ => Shape
      (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).g) (Input.shapes z) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × (delta% ρ.2).K.V) × Shape (delta% (delta% ρ.1).2).g) × Voice (delta% ρ.2)) (fun ρ => Frame.Cmd
      (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% ρ.2)) (Input.Cmd z r) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × (delta% ρ.2).K.V) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Voice (delta% ρ.2))
      (Input.Voices z a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × (delta% ρ.2).K.V) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (Input.shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => (delta% ρ.2).K.V)
      (Input.loc z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) i) (delta% a.1)) r) t) (delta% b.1)) f))) :
    x.molten ω i h.sings t ht = (x.pane ω (hot z i) h.1).ker f := by
  have s := (x.depicts_smelt ω i h.sings ht).shows
  have l : x.charm t i = (x.scene (hot z i)).ker f := by
    (suffices q0 : ∀ (capture : Frame) (i : capture.K.V) (capture_1 : Shape capture.g) {r : Voice capture_1} {t : Frame.Cmd capture r} (capture_2 : Shape capture.g)
       (f : Shape.Hom capture_1 capture_2), t i = Frame.tap capture r f i → ∀ (x : Bundle (Catalog.tokens capture.C) capture_1), Kiln.glass x (some i) (Kiln.melted r t i 0) = Mold.ker (Kiln.glass x (some i) 0) f from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Frame
        let q11 := Input.shapes z
        let q64 := hot z i
        let q66 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f
        have q94 := fun (q1 : ShelfModel.Stage) => have q92 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q90 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → (q2 (q5.run i)).K.V) (q7 : Rep q5.stage i q6) =>
          have q88 := (fun (q8 : Reidx q5.stage) (q9 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q8.run i))).g) (q10 : Rep q8.stage a.val q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run
          (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q5) q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_readType _
          (fun ρ => Voice ρ.2) _ _ q13 :); have q86 := (fun (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → Voice (q9 (q15.run i))) (q17 : Rep q15.stage r q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _
          (fun i => q2 (q5.run (q8.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q9
          (q15.run i)) q18 (@Rep.reidx _ q11 _ a.val q9 q10 q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Input.Voices z a) _ r _ q16 q19 q17 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Frame.Cmd ρ.1.1.2 ρ.2) _ _ q20 :); have q84 := (fun (q22 : Reidx q15.stage) (q23 : (i : ShelfModel.Sample) → Frame.Cmd (q2 (q5.run (q8.run (q15.run (q22.run i))))) (q16 (q22.run i))) (q24 : Rep q22.stage t q23) => have q82 := (fun
          (q25 : Reidx q22.stage) (q26 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q8.run (q15.run (q22.run (q25.run i)))))).g) (q27 : Rep q25.stage b.val q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _
          (fun i => q2 (q5.run (q8.run (q15.run (q22.run (q25.run i)))))) (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q15) q22) q25) :);
          have q29 := (Rep.reidx (@Rep.reidx _ q11 _ a.val _ (@Rep.reidx _ q11 _ a.val q9 q10 q15) q22) q25 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q9 (q15.run (q22.run
          (q25.run i)))) q28 q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q11 _ b.val _ q26 q30 q27 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q31 :); have q37 := (Rep.reidx
          (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q6 q7 q8) q15) q22) q25 :); have q80 := (fun (q33 : Reidx q25.stage) (q34 : (i : ShelfModel.Sample) → Shape.Hom (q9 (q15.run (q22.run (q25.run (q33.run i))))) (q26
          (q33.run i))) (q35 : Rep q33.stage f q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q8.run (q15.run (q22.run (q25.run (q33.run i))))))) (@Transfer.Prog.models_empty q33.stage)
          (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q15) q22) q25) q33) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K.V) (Input.loc z) _ i _
          (fun i => q6 (q8.run (q15.run (q22.run (q25.run (q33.run i)))))) q36 (Rep.reidx q37 q33) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q11 _ a.val _ (fun i => q9 (q15.run (q22.run (q25.run
          (q33.run i))))) q38 (@Rep.reidx _ q11 _ a.val _ q29 q33) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Input.Voices z a) _ r _ (fun i => q16 (q22.run (q25.run (q33.run i)))) q39 (@Rep.reidx _ _ _ r _
          (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q16 q17 q22) q25) q33) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.1.2 ρ.2) (Input.Cmd z r) _ t _ (fun i => q23 (q25.run (q33.run i))) q40 (@Rep.reidx _ _ _ t _
          (@Rep.reidx _ _ _ t q23 q24 q25) q33) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.1.1.2.g) q11 _ b.val _ (fun i => q26 (q33.run i)) q41 (@Rep.reidx _ q11 _ b.val q26 q27 q33) :);
          have q43 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.2) (Input.Map z a b) _ f _ q34 q42 q35 :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.1.2 ρ.1.1.1.1.1.2 = Frame.tap ρ.1.1.1.1.1.1.2 ρ.1.1.1.2 ρ.2 ρ.1.1.1.1.1.2) _ _ q43 :); have q79 := (fun (q45 : Reidx q33.stage) (q46 : ∀ (i : ShelfModel.Sample), q23 (q25.run (q33.run (q45.run i))) (q6 (q8.run (q15.run
          (q22.run (q25.run (q33.run (q45.run i))))))) = Frame.tap (q2 (q5.run (q8.run (q15.run (q22.run (q25.run (q33.run (q45.run i)))))))) (q16 (q22.run (q25.run (q33.run (q45.run i))))) (q34 (q45.run i)) (q6 (q8.run (q15.run (q22.run
          (q25.run (q33.run (q45.run i)))))))) => have q47 := (Rep.reidx (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q15) q22) q25) q33) q45 :);
          have q48 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q8.run (q15.run (q22.run (q25.run (q33.run (q45.run i)))))))) (@Transfer.Prog.models_empty q45.stage) q47 :);
          have q49 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q9 (q15.run (q22.run (q25.run (q33.run (q45.run i)))))) q48 (@Rep.reidx _ q11 _ a.val _ (@Rep.reidx _ q11 _ a.val _ q29 q33) q45) :);
          have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q49 :); have q59 := (Rep.reidx (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q16 q17 q22) q25) q33) q45 :);
          have q78 := (fun (q51 : Reidx q45.stage) (q52 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q5.run (q8.run (q15.run (q22.run (q25.run (q33.run (q45.run (q51.run i))))))))).C) (q9 (q15.run (q22.run (q25.run (q33.run
          (q45.run (q51.run i)))))))) (q53 : Rep q51.stage x q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q8.run (q15.run (q22.run (q25.run (q33.run (q45.run (q51.run i)))))))))
          (@Transfer.Prog.models_empty q51.stage) (@Rep.reidx _ q4 _ z.f _ q47 q51) :); have q55 := (Rep.reidx (@Rep.reidx _ q11 _ a.val _ (@Rep.reidx _ q11 _ a.val _ q29 q33) q45) q51 :); have q56 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.2.g) q11 _ a.val _ (fun i => q9 (q15.run (q22.run (q25.run (q33.run (q45.run (q51.run i))))))) q54 q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2)
          (batches a) _ x _ q52 q56 q53 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K.V) (Input.loc z) _ i _ (fun i => q6 (q8.run (q15.run (q22.run (q25.run (q33.run (q45.run (q51.run i)))))))) q57 (@Rep.reidx _ _ _ i _
          (@Rep.reidx _ _ _ i _ (Rep.reidx q37 q33) q45) q51) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.1.2) (Input.Voices z a) _ r _ (fun i => q16 (q22.run (q25.run (q33.run (q45.run (q51.run i)))))) q58
          (Rep.reidx q59 q51) :); have q61 := (Rep.reidx (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t q23 q24 q25) q33) q45) q51 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.1.1.2 ρ.2)
          (Input.Cmd z r) _ t _ (fun i => q23 (q25.run (q33.run (q45.run (q51.run i))))) q60 q61 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@charm._proof_1 z a x r t i) _ q62 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _
          (hot._proof_1 z i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q54 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _ (Rep.reidx q37 q33) q45) q51)) :); have q67 := (@Transfer.Prog.models_push q51.stage ((_ : PUnit.{1}) × Frame)
          (fun ρ => Option ρ.2.K.V) (modes z) q66 q64 (fun i => ⟨PUnit.unit, q2 (q5.run (q8.run (q15.run (q22.run (q25.run (q33.run (q45.run (q51.run i))))))))⟩) (fun i => some (q6 (q8.run (q15.run (q22.run (q25.run (q33.run (q45.run
          (q51.run i))))))))) q54 q65 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q11 _ a.val _ (fun i => q9 (q15.run (q22.run (q25.run (q33.run (q45.run (q51.run i))))))) q67 q55 :);
          have q69 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q11 _ b.val _ (fun i => q26 (q33.run (q45.run (q51.run i)))) q68 (@Rep.reidx _ q11 _ b.val _ (@Rep.reidx _ q11 _ b.val _
          (@Rep.reidx _ q11 _ b.val q26 q27 q33) q45) q51) :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@scene._proof_1 z a x q64) _ (@Transfer.Prog.models_push _ _ _ _ _ q64 _ _ q57 q65) :);
          have q71 := (@Transfer.Prog.models_push q51.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Mold ρ.1.1.1.2 ρ.1.1.2 ρ.1.2) (scenes q64 a) (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q11 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Shape ρ.1.2.g) q11 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) q66 q64) a.val) b.val) (scene x q64) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q8.run (q15.run (q22.run (q25.run (q33.run (q45.run (q51.run i))))))))⟩, some (q6 (q8.run
          (q15.run (q22.run (q25.run (q33.run (q45.run (q51.run i))))))))⟩, q9 (q15.run (q22.run (q25.run (q33.run (q45.run (q51.run i))))))⟩, q26 (q33.run (q45.run (q51.run i)))⟩) (fun i => Kiln.glass (q52 i) (some (q6 (q8.run (q15.run
          (q22.run (q25.run (q33.run (q45.run (q51.run i))))))))) 0) q69 q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (Input.Map z a b) _ f _ (fun i => q34 (q45.run (q51.run i))) q71
          (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q34 q35 q45) q51) :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@Scene.ker._proof_1 z a b q64 (scene x q64) f) _ q72 :); have q74 := (Transfer.tr_eq _ _ (charm x t i) (Scene.ker
          (scene x q64) f) _ _ q63 q73 :); have q76 := (fun (q75 : ShelfModel.Sample) => q0 _ _ _ _ _ (q46 (q51.run q75)) (q52 q75) :); (Transfer.doneBase q51.stage _ (Transfer.finish _ _ q74 q76) :) :); (Transfer.discharge _ _
          (batches a) _ _ q50 q78 :) :); (Transfer.dischargeProof _ _ _ e _ q44 q79 :) :); (Transfer.discharge _ _ (Input.Map z a b) _ _ q32 q80 :) :); (Transfer.discharge _ _ q11 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q15) q22))) q82 :) :); (Transfer.discharge _ _
          (Input.Cmd z r) _ _ q21 q84 :) :); (Transfer.discharge _ _ (Input.Voices z a) _ _ q14 q86 :) :); (Transfer.discharge _ _ q11 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q88 :) :); (Transfer.discharge _ _ (Input.loc z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2
          (@Transfer.Prog.models_empty q1) q3)) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q92 :)
        exact Transfer.doneClose _ _ q94); clear x i r t molten_exact h ht f e s; intro capture i capture r t capture f e x)
    simp [Kiln.melted,e,Frame.tap,Function.comp_def,Voice.cast_code,Mold.ker,Mold.stamp,Kiln.glass]
    rfl
  rw [l] at s; exact s.eq ((x.shows _ _ h.1).ker _)

open Classical in
theorem molten_blind (h : x.Clear r) (mask : IPred z.loc) :
    x.molten ω i h.sings _ (Input.valid_blind mask) =
      if i ∈ mask then ⊥ else x.pane ω (hot z i) h.1 := by
  split_ifs with e
  · rw [x.molten_exact _ _ h _ (HX.Knobs.id a)]
    · have h := (x.pane ω (hot z i) h.1).dim_ker_add_image (HX.Knobs.id a)
      simpa using h
    (suffices q0 : ∀ (capture : Frame) (mask : capture.K.V → Prop) (i : capture.K.V), mask i → ∀ (capture_1 : Shape capture.g) {r : Voice capture_1}, Frame.blind capture r mask i = Frame.tap capture r LinearMap.id i from (by
        set_option backward.isDefEq.respectTransparency false in
        have q15 := @ieval._proof_1 (Input.loc z) (fixed Prop) mask i
        let q29 := Input.shapes z
        let q47 := Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Voice ρ.2) (Input.Voices z a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × ρ.2.K.V) (fun ρ => Shape ρ.1.2.g) q29
          (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => ρ.2.K.V) (Input.loc z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) i) a.val) r
        have q68 := fun (q1 : ShelfModel.Stage) => have q66 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.loc z) _ (fun i =>
          (q2 i).K.V) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q6 (@Transfer.tr_std q1 Type Prop) :);
          have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q64 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → (q2 (q9.run i)).K.V → Prop) (q11 : Rep q9.stage mask q10) => have q62 := (fun
          (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → (q2 (q9.run (q12.run i))).K.V) (q14 : Rep q12.stage i q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q9.run
          (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q9) q12) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (Input.loc z) _ (fun i => (q2 (q9.run (q12.run i))).K.V) (@Transfer.Prog.models_empty q12.stage) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
          (fixed Prop) _ (fun i => Prop) q18 (@Transfer.tr_std q12.stage Type Prop) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr (Input.loc z) (fixed Prop)) _ mask _ (fun i => q10 (q12.run i)) q19
          (@Rep.reidx _ _ _ mask q10 q11 q12) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Input.loc z) _ i _ q13 q20 q14 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval mask i) _
          (fun i => q10 (q12.run i) (q13 i)) (@Transfer.Prog.models_empty q12.stage) (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q21) :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q22 :); have q61 := (fun
          (q24 : Reidx q12.stage) (q25 : ∀ (i : ShelfModel.Sample), q10 (q12.run (q24.run i)) (q13 (q24.run i))) => have q59 := (fun (q26 : Reidx q24.stage) (q27 : (i : ShelfModel.Sample) → Shape (q2 (q9.run (q12.run (q24.run
          (q26.run i))))).g) (q28 : Rep q26.stage a.val q27) => have q30 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q12) q24) q26 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2
          (q9.run (q12.run (q24.run (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q29 _ a.val _ q27 q31 q28 :); have q33 := (Transfer.Prog.rep_readType _
          (fun ρ => Voice ρ.2) _ _ q32 :); have q57 := (fun (q34 : Reidx q26.stage) (q35 : (i : ShelfModel.Sample) → Voice (q27 (q34.run i))) (q36 : Rep q34.stage r q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q2 (q9.run (q12.run (q24.run (q26.run (q34.run i)))))) (@Transfer.Prog.models_empty q34.stage) (@Rep.reidx _ _ _ z.f _ q30 q34) :); have q38 := (Rep.reidx (@Rep.reidx _ _ _ i _
          (@Rep.reidx _ _ _ i q13 q14 q24) q26) q34 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K.V) (Input.loc z) _ i _ (fun i => q13 (q24.run (q26.run (q34.run i)))) q37 q38 :); have q40 := (Transfer.Prog.models_push _
          (fun ρ => Shape ρ.1.2.g) q29 _ a.val _ (fun i => q27 (q34.run i)) q39 (@Rep.reidx _ q29 _ a.val q27 q28 q34) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Input.Voices z a) _ r _ q35 q40 q36 :);
          have q42 := (Rep.reidx (@Rep.reidx _ _ _ mask _ (@Rep.reidx _ _ _ mask _ (@Rep.reidx _ _ _ mask q10 q11 q12) q24) q26) q34 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q29 _ a.val _ (fun i => q27
          (q34.run i)) q37 (@Rep.reidx _ q29 _ a.val q27 q28 q34) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Input.Voices z a) _ r _ q35 q43 q36 :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2.K.V → Prop) (IPred (Input.loc z)) _ mask _ (fun i => q10 (q12.run (q24.run (q26.run (q34.run i))))) q44 q42 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.blind._proof_1 z a r mask) _ q45 :);
          have q48 := (@Transfer.Prog.models_push q34.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × ρ.2.K.V) × Shape ρ.1.2.g) × Voice ρ.2) (fun ρ => Frame.Cmd ρ.1.1.1.2 ρ.2) (Input.Cmd z r) q47 (Input.blind z r mask) (fun i =>
          ⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q12.run (q24.run (q26.run (q34.run i)))))⟩, q13 (q24.run (q26.run (q34.run i)))⟩, q27 (q34.run i)⟩, q35 i⟩) (fun i => Frame.blind (q2 (q9.run (q12.run (q24.run (q26.run (q34.run i)))))) (q35 i) (q10
          (q12.run (q24.run (q26.run (q34.run i)))))) q41 q46 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.1.1.2.g) q29 _ a.val _ (fun i => q27 (q34.run i)) q48 (@Rep.reidx _ q29 _ a.val q27 q28 q34) :);
          have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_1 z a) _ q43 :); have q51 := (@Transfer.Prog.models_push q34.stage
          ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × ρ.2.K.V) × Shape ρ.1.2.g) × Voice ρ.2) × Frame.Cmd ρ.1.1.1.2 ρ.2) × Shape ρ.1.1.1.1.2.g) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.2) (Input.Map z a a) (Transfer.Prog.push
          ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × ρ.2.K.V) × Shape ρ.1.2.g) × Voice ρ.2) × Frame.Cmd ρ.1.1.1.2 ρ.2) (fun ρ => Shape ρ.1.1.1.1.2.g) q29 (Transfer.Prog.push
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × ρ.2.K.V) × Shape ρ.1.2.g) × Voice ρ.2) (fun ρ => Frame.Cmd ρ.1.1.1.2 ρ.2) (Input.Cmd z r) q47 (Input.blind z r mask)) a.val) (Knobs.id a) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q12.run
          (q24.run (q26.run (q34.run i)))))⟩, q13 (q24.run (q26.run (q34.run i)))⟩, q27 (q34.run i)⟩, q35 i⟩, Frame.blind (q2 (q9.run (q12.run (q24.run (q26.run (q34.run i)))))) (q35 i) (q10 (q12.run (q24.run (q26.run (q34.run i)))))⟩, q27
          (q34.run i)⟩) (fun i => LinearMap.id) q49 q50 :); have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.1.2 ρ.1.1.1.1.1.2 = Frame.tap ρ.1.1.1.1.1.1.2 ρ.1.1.1.2 ρ.2 ρ.1.1.1.1.1.2) _ _ q51 :); have q55 := (fun
          (q53 : ShelfModel.Sample) => @q0 _ _ _ (q25 (q26.run (q34.run q53))) (q27 (q34.run q53)) (q35 q53) :); (Transfer.doneBase q34.stage _ (Transfer.finish _ _ q52 q55) :) :); (Transfer.discharge _ _
          (Input.Voices z a) _ _ q33 q57 :) :); (Transfer.discharge _ _ q29 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _
          (Rep.reidx (Rep.reidx q3 q9) q12) q24))) q59 :) :); (Transfer.dischargeProof _ _ _ e _ q23 q61 :) :); (Transfer.discharge _ _ (Input.loc z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q9))) q62 :) :); (Transfer.discharge _ _ (IPred (Input.loc z)) _ _ q8 q64 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q66 :)
        exact Transfer.doneClose _ _ q68); clear i r molten_blind h mask e; intro capture mask i e capture r); simp [Frame.blind,e,Frame.tap]
  · exact x.molten_empty _ _ h _ (by (suffices q0 : ∀ (capture : Frame) (mask : capture.K.V → Prop) (i : capture.K.V), ¬mask i → ∀ (capture_1 : Shape capture.g) {r : Voice capture_1}, Frame.blind capture r mask i = 0 from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         have q15 := @ieval._proof_1 (Input.loc z) (fixed Prop) mask i
                                         have q64 := fun (q1 : ShelfModel.Stage) => have q62 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
                                           (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                           (Input.loc z) _ (fun i => (q2 i).K.V) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q6
                                           (@Transfer.tr_std q1 Type Prop) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q60 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → (q2
                                           (q9.run i)).K.V → Prop) (q11 : Rep q9.stage mask q10) => have q58 := (fun (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → (q2 (q9.run (q12.run i))).K.V) (q14 : Rep q12.stage i q13) =>
                                           have q16 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q9) q12) :);
                                           have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.loc z) _ (fun i => (q2 (q9.run
                                           (q12.run i))).K.V) (@Transfer.Prog.models_empty q12.stage) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q18
                                           (@Transfer.tr_std q12.stage Type Prop) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr (Input.loc z) (fixed Prop)) _ mask _ (fun i => q10 (q12.run i)) q19
                                           (@Rep.reidx _ _ _ mask q10 q11 q12) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Input.loc z) _ i _ q13 q20 q14 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Prop)
                                           (fixed Prop) _ (ieval mask i) _ (fun i => q10 (q12.run i) (q13 i)) (@Transfer.Prog.models_empty q12.stage) (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q21) :); have q23 := (Transfer.Prog.tr_readProp _
                                           (fun ρ => ρ.2) _ _ q22 :); have q56 := (fun (q24 : Reidx q12.stage) (q25 : ∀ (i : ShelfModel.Sample), ¬q10 (q12.run (q24.run i)) (q13 (q24.run i))) => have q54 := (fun (q26 : Reidx q24.stage)
                                           (q27 : (i : ShelfModel.Sample) → Shape (q2 (q9.run (q12.run (q24.run (q26.run i))))).g) (q28 : Rep q26.stage a.val q27) => have q29 := (Rep.reidx (Rep.reidx (Rep.reidx
                                           (Rep.reidx q3 q9) q12) q24) q26 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q9.run (q12.run (q24.run (q26.run i)))))
                                           (@Transfer.Prog.models_empty q26.stage) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q27 q30 q28 :); have q32 := (Transfer.Prog.rep_readType _
                                           (fun ρ => Voice ρ.2) _ _ q31 :); have q52 := (fun (q33 : Reidx q26.stage) (q34 : (i : ShelfModel.Sample) → Voice (q27 (q33.run i))) (q35 : Rep q33.stage r q34) =>
                                           have q36 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q9.run (q12.run (q24.run (q26.run (q33.run i)))))) (@Transfer.Prog.models_empty q33.stage)
                                           (@Rep.reidx _ _ _ z.f _ q29 q33) :); have q37 := (Rep.reidx (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q13 q14 q24) q26) q33 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K.V)
                                           (Input.loc z) _ i _ (fun i => q13 (q24.run (q26.run (q33.run i)))) q36 q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (Input.shapes z) _ a.val _ (fun i => q27
                                           (q33.run i)) q38 (@Rep.reidx _ _ _ a.val q27 q28 q33) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Input.Voices z a) _ r _ q34 q39 q35 :); have q41 := (Rep.reidx
                                           (@Rep.reidx _ _ _ mask _ (@Rep.reidx _ _ _ mask _ (@Rep.reidx _ _ _ mask q10 q11 q12) q24) q26) q33 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _
                                           (fun i => q27 (q33.run i)) q36 (@Rep.reidx _ _ _ a.val q27 q28 q33) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Input.Voices z a) _ r _ q34 q42 q35 :);
                                           have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K.V → Prop) (IPred (Input.loc z)) _ mask _ (fun i => q10 (q12.run (q24.run (q26.run (q33.run i))))) q43 q41 :);
                                           have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.blind._proof_1 z a r mask) _ q44 :); have q46 := (@Transfer.Prog.models_push q33.stage
                                           ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × ρ.2.K.V) × Shape ρ.1.2.g) × Voice ρ.2) (fun ρ => Frame.Cmd ρ.1.1.1.2 ρ.2) (Input.Cmd z r) (Transfer.Prog.push
                                           ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Voice ρ.2) (Input.Voices z a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × ρ.2.K.V) (fun ρ => Shape ρ.1.2.g)
                                           (Input.shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => ρ.2.K.V) (Input.loc z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) i) a.val) r)
                                           (Input.blind z r mask) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q12.run (q24.run (q26.run (q33.run i)))))⟩, q13 (q24.run (q26.run (q33.run i)))⟩, q27 (q33.run i)⟩, q34 i⟩) (fun i => Frame.blind (q2
                                           (q9.run (q12.run (q24.run (q26.run (q33.run i)))))) (q34 i) (q10 (q12.run (q24.run (q26.run (q33.run i)))))) q40 q45 :); have q47 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                           ρ.2 ρ.1.1.1.2 = 0) _ _ q46 :); have q50 := (fun (q48 : ShelfModel.Sample) => @q0 _ _ _ (q25 (q26.run (q33.run q48))) (q27 (q33.run q48)) (q34 q48) :); (Transfer.doneBase q33.stage _
                                           (Transfer.finish _ _ q47 q50) :) :); (Transfer.discharge _ _ (Input.Voices z a) _ _ q32 q52 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                           (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q9) q12) q24))) q54 :) :);
                                           (Transfer.dischargeProof _ _ _ e _ (Transfer.tr_not (i ∈ mask) _ q23) q56 :) :); (Transfer.discharge _ _ (Input.loc z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                           (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q9))) q58 :) :); (Transfer.discharge _ _ (IPred (Input.loc z)) _ _ q8 q60 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q62 :)
                                         exact Transfer.doneClose _ _ q64); clear i r molten_blind h mask e; intro capture mask i e capture r); simp [Frame.blind,e])

set_option maxHeartbeats 4000000 in
theorem molten_stereo {s : z.Voices b} {y : Batch b}
    (h : x.Clear r) (k : y.Clear s) {u : z.Cmd s} (ht : z.Valid t) (hu : z.Valid u) :
    (x.pair y).molten ω i (h.pair k).sings _ (ht.stereo hu) =
      (x.molten ω i h.sings t ht).prod (y.molten ω i k.sings u hu) := by
  refine Shows.eq (((x.pair y).depicts_smelt ω i (h.pair k).sings (ht.stereo hu)).shows.same ?_)
    ((x.depicts_smelt ω i h.sings ht).shows.prod (y.depicts_smelt ω i k.sings hu).shows)
  (suffices q0 : ∀ (capture : Frame) (i : capture.K.V) (capture_1 capture_2 : Shape capture.g) (x : Bundle
     (Catalog.tokens capture.C) capture_1) {y : Bundle (Catalog.tokens capture.C) capture_2} {r : Voice capture_1} {s : Voice capture_2} {t : Frame.Cmd capture r} {u : Frame.Cmd capture s}, Mold.Same (Kiln.glass (Bundle.prod x y) (some i)
     (Kiln.melted (Voice.prod r s) (Frame.stereo capture t u) i 0)) (Mold.pair (Kiln.glass x (some i) (Kiln.melted r t i 0)) (Kiln.glass y (some i) (Kiln.melted s u i 0))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q10 := Input.shapes z
      let q63 := hot z i
      have q70 := @charm._proof_1 z (prod a b) (pair x y) (Input.prodVoice z r s) (Input.stereo z t u) i
      have q89 := @Scene.pair._proof_1 z a b q63 (charm x t i) (charm y u i)
      have q134 := fun (q1 : ShelfModel.Stage) => have q132 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q130 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2 (q4.run i)).K.V) (q6 : Rep q4.stage i q5) =>
        have q128 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q7.run i))).g) (q9 : Rep q7.stage a.val q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2
        (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q11 :); have q127 := (fun (q13 : Reidx q7.stage)
        (q14 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q7.run (q13.run i)))).g) (q15 : Rep q13.stage b.val q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run
        (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q13.run i)) q16
        (@Rep.reidx _ q10 _ a.val q8 q9 q13) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q17 :); have q126 := (fun (q19 : Reidx q13.stage) (q20 : (i : ShelfModel.Sample) → Bundle
        (Catalog.tokens (q2 (q4.run (q7.run (q13.run (q19.run i))))).C) (q8 (q13.run (q19.run i)))) (q21 : Rep q19.stage x q20) => have q22 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q13) q19 :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q13.run (q19.run i))))) (@Transfer.Prog.models_empty q19.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.2.g) q10 _ b.val _ (fun i => q14 (q19.run i)) q23 (Rep.reidx q15 q19) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q24 :); have q125 := (fun (q26 : Reidx q19.stage)
        (q27 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q7.run (q13.run (q19.run (q26.run i)))))).C) (q14 (q19.run (q26.run i)))) (q28 : Rep q26.stage y q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q13.run (q19.run (q26.run i)))))) (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ _ _ z.f _ q22 q26) :); have q30 := (Rep.reidx (@Rep.reidx _ q10 _ a.val _
        (@Rep.reidx _ q10 _ a.val q8 q9 q13) q19) q26 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q13.run (q19.run (q26.run i)))) q29 q30 :); have q32 := (Transfer.Prog.rep_readType _
        (fun ρ => Voice ρ.2) _ _ q31 :); have q58 := (Rep.reidx (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q5 q6 q7) q13) q19) q26 :); have q123 := (fun (q33 : Reidx q26.stage) (q34 : (i : ShelfModel.Sample) → Voice (q8
        (q13.run (q19.run (q26.run (q33.run i)))))) (q35 : Rep q33.stage r q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q13.run (q19.run (q26.run (q33.run i)))))))
        (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q22 q26) q33) :); have q37 := (Rep.reidx (@Rep.reidx _ q10 _ b.val _ (Rep.reidx q15 q19) q26) q33 :); have q38 := (Transfer.Prog.models_push _
        (fun ρ => Shape ρ.2.g) q10 _ b.val _ (fun i => q14 (q19.run (q26.run (q33.run i)))) q36 q37 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q38 :); have q121 := (fun (q40 : Reidx q33.stage)
        (q41 : (i : ShelfModel.Sample) → Voice (q14 (q19.run (q26.run (q33.run (q40.run i)))))) (q42 : Rep q40.stage s q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run
        (q13.run (q19.run (q26.run (q33.run (q40.run i)))))))) (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q22 q26) q33) q40) :); have q44 := (Transfer.Prog.models_push _
        (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q13.run (q19.run (q26.run (q33.run (q40.run i)))))) q43 (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val _ q30 q33) q40) :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
        Voice ρ.2) (Input.Voices z a) _ r _ (fun i => q34 (q40.run i)) q44 (@Rep.reidx _ _ _ r q34 q35 q40) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q45 :); have q119 := (fun (q47 : Reidx q40.stage)
        (q48 : (i : ShelfModel.Sample) → Frame.Cmd (q2 (q4.run (q7.run (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run i))))))))) (q34 (q40.run (q47.run i)))) (q49 : Rep q47.stage t q48) => have q50 := (Rep.reidx
        (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q22 q26) q33) q40) q47 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q13.run (q19.run
        (q26.run (q33.run (q40.run (q47.run i))))))))) (@Transfer.Prog.models_empty q47.stage) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ b.val _ (fun i => q14 (q19.run (q26.run (q33.run (q40.run
        (q47.run i)))))) q51 (@Rep.reidx _ q10 _ b.val _ (@Rep.reidx _ q10 _ b.val _ q37 q40) q47) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Input.Voices z b) _ s _ (fun i => q41 (q47.run i)) q52
        (@Rep.reidx _ _ _ s q41 q42 q47) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q53 :); have q59 := (Rep.reidx (Rep.reidx (Rep.reidx q58 q33) q40) q47 :); have q74 := (Rep.reidx
        (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q20 q21 q26) q33) q40) q47 :); have q117 := (fun (q55 : Reidx q47.stage) (q56 : (i : ShelfModel.Sample) → Frame.Cmd (q2 (q4.run (q7.run (q13.run (q19.run (q26.run
        (q33.run (q40.run (q47.run (q55.run i)))))))))) (q41 (q47.run (q55.run i)))) (q57 : Rep q55.stage u q56) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q13.run
        (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))))) (@Transfer.Prog.models_empty q55.stage) (@Rep.reidx _ _ _ z.f _ q50 q55) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K.V) (Input.loc z) _ i _ (fun i =>
        q5 (q7.run (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i))))))))) q60 (Rep.reidx q59 q55) :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (hot._proof_1 z i) _ q61 :);
        have q64 := (@Transfer.Prog.models_push q55.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q63 (fun i => ⟨PUnit.unit, q2
        (q4.run (q7.run (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))))⟩) (fun i => some (q5 (q7.run (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))))) q60 q62 :); have q65 := (Rep.reidx
        (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val _ q30 q33) q40) q47) q55 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q13.run (q19.run (q26.run
        (q33.run (q40.run (q47.run (q55.run i)))))))) q60 q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ b.val _ (fun i => q14 (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i))))))) q66
        (@Rep.reidx _ q10 _ b.val _ (@Rep.reidx _ q10 _ b.val _ (@Rep.reidx _ q10 _ b.val _ q37 q40) q47) q55) :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 z a.val b.val) _ q67 :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ ((prod a b).val) _ (fun i => Shape.prod (q8 (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))) (q14 (q19.run (q26.run (q33.run (q40.run
        (q47.run (q55.run i)))))))) q64 q68 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))) q60 q65 :);
        have q72 := (Rep.reidx (@Rep.reidx _ q10 _ b.val _ (@Rep.reidx _ q10 _ b.val _ q37 q40) q47) q55 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ b.val _ (fun i => q14 (q19.run (q26.run (q33.run (q40.run
        (q47.run (q55.run i))))))) q71 q72 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.1.2) (batches a) _ x _ (fun i => q20 (q26.run (q33.run (q40.run (q47.run (q55.run i)))))) q73
        (Rep.reidx q74 q55) :); have q76 := (Rep.reidx (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y q27 q28 q33) q40) q47) q55 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Bundle
        (Catalog.tokens ρ.1.1.1.2.C) ρ.1.2) (batches b) _ y _ (fun i => q27 (q33.run (q40.run (q47.run (q55.run i))))) q75 q76 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (@pair._proof_1 z a b x y) _ q77 :);
        have q79 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ ((prod a b).val) _ (fun i => Shape.prod (q8 (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))) (q14 (q19.run (q26.run (q33.run (q40.run
        (q47.run (q55.run i)))))))) q60 q68 :); have q80 := (@Transfer.Prog.models_push q55.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches (prod a b)) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (prod a b).val) (pair x y) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q7.run (q13.run (q19.run
        (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))))⟩, Shape.prod (q8 (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))) (q14 (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))⟩) (fun i =>
        Bundle.prod (q20 (q26.run (q33.run (q40.run (q47.run (q55.run i)))))) (q27 (q33.run (q40.run (q47.run (q55.run i)))))) q79 q78 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K.V) (Input.loc z) _ i _ (fun i => q5
        (q7.run (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i))))))))) q80 (Rep.reidx q59 q55) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Input.Voices z a) _ r _ (fun i => q34 (q40.run (q47.run
        (q55.run i)))) q73 (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q34 q35 q40) q47) q55) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Input.Voices z b) _ s _ (fun i => q41 (q47.run
        (q55.run i))) q82 (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s q41 q42 q47) q55) :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.prodVoice._proof_2 z a b r s) _ q83 :); have q85 := (@Transfer.Prog.models_push q55.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × ρ.1.1.2.K.V) (fun ρ => Voice ρ.1.1.2) (Input.Voices z (prod a b)) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => ρ.1.1.2.K.V) (Input.loc z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) (batches (prod a b)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (prod a b).val)
        (pair x y)) i) (Input.prodVoice z r s) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))))⟩, Shape.prod (q8 (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run
        (q55.run i)))))))) (q14 (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))⟩, Bundle.prod (q20 (q26.run (q33.run (q40.run (q47.run (q55.run i)))))) (q27 (q33.run (q40.run (q47.run (q55.run i)))))⟩, q5 (q7.run (q13.run
        (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i))))))))⟩) (fun i => Voice.prod (q34 (q40.run (q47.run (q55.run i)))) (q41 (q47.run (q55.run i)))) q81 q84 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Input.stereo._proof_1 z a b r s t u) _ (@Transfer.Prog.models_push _ _ _ _ _ u _ q56 (@Transfer.Prog.models_push _ _ _ _ _ t _ _ q83 (@Rep.reidx _ _ _ t q48 q49 q55)) q57) :); have q87 := (@Transfer.Prog.models_push q55.stage
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × ρ.1.1.2.K.V) × Voice ρ.1.1.2) (fun ρ => Frame.Cmd ρ.1.1.1.1.2 ρ.2) (Input.Cmd z (Input.prodVoice z r s)) (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × ρ.1.1.2.K.V) (fun ρ => Voice ρ.1.1.2) (Input.Voices z (prod a b)) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => ρ.1.1.2.K.V) (Input.loc z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) (batches (prod a b)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (prod a b).val)
        (pair x y)) i) (Input.prodVoice z r s)) (Input.stereo z t u) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))))⟩, Shape.prod (q8 (q13.run (q19.run (q26.run
        (q33.run (q40.run (q47.run (q55.run i)))))))) (q14 (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))⟩, Bundle.prod (q20 (q26.run (q33.run (q40.run (q47.run (q55.run i)))))) (q27 (q33.run (q40.run (q47.run
        (q55.run i)))))⟩, q5 (q7.run (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i))))))))⟩, Voice.prod (q34 (q40.run (q47.run (q55.run i)))) (q41 (q47.run (q55.run i)))⟩) (fun i => Frame.stereo (q2 (q4.run (q7.run
        (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))))) (q48 (q55.run i)) (q56 i)) q85 q86 :); have q88 := (@Transfer.Prog.models_push q55.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Mold ρ.1.1.2 ρ.1.2 ρ.2) (scenes q63 (prod a b)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Shape ρ.1.2.g) q10
        (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q63) (prod a b).val) (charm (pair x y) (Input.stereo z t u) i)
        (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))))⟩, some (q5 (q7.run (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))))⟩, Shape.prod (q8
        (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))) (q14 (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))⟩) (fun i => Kiln.glass (Bundle.prod (q20 (q26.run (q33.run (q40.run (q47.run
        (q55.run i)))))) (q27 (q33.run (q40.run (q47.run (q55.run i)))))) (some (q5 (q7.run (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))))) (Kiln.melted (Voice.prod (q34 (q40.run (q47.run (q55.run i)))) (q41
        (q47.run (q55.run i)))) (Frame.stereo (q2 (q4.run (q7.run (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))))) (q48 (q55.run i)) (q56 i)) (q5 (q7.run (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run
        (q55.run i))))))))) 0)) q69 (Transfer.Prog.rep_read _ _ _ _ _ q70 _ q87) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q20 (q26.run (q33.run (q40.run (q47.run
        (q55.run i)))))) q71 (Rep.reidx q74 q55) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K.V) (Input.loc z) _ i _ (fun i => q5 (q7.run (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i))))))))) q90
        (Rep.reidx q59 q55) :); have q92 := (Rep.reidx (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q34 q35 q40) q47) q55 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.1.2) (Input.Voices z a) _ r _ (fun i => q34 (q40.run
        (q47.run (q55.run i)))) q91 q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.1.1.2 ρ.2) (Input.Cmd z r) _ t _ (fun i => q48 (q55.run i)) q93 (@Rep.reidx _ _ _ t q48 q49 q55) :);
        have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@charm._proof_1 z a x r t i) _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q10 _ a.val _ (fun i => q8 (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run
        (q55.run i)))))))) q64 q65 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q10 _ b.val _ (fun i => q14 (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i))))))) q96 q72 :);
        have q98 := (@Transfer.Prog.models_push q55.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Mold ρ.1.1.1.2 ρ.1.1.2 ρ.1.2) (scenes q63 a) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q10 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Shape ρ.1.2.g) q10 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q63) a.val) b.val) (charm x t i) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run
        (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))))⟩, some (q5 (q7.run (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))))⟩, q8 (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run
        (q55.run i)))))))⟩, q14 (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i))))))⟩) (fun i => Kiln.glass (q20 (q26.run (q33.run (q40.run (q47.run (q55.run i)))))) (some (q5 (q7.run (q13.run (q19.run (q26.run (q33.run (q40.run
        (q47.run (q55.run i)))))))))) (Kiln.melted (q34 (q40.run (q47.run (q55.run i)))) (q48 (q55.run i)) (q5 (q7.run (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i))))))))) 0)) q97 q95 :);
        have q99 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ b.val _ (fun i => q14 (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i))))))) q60 q72 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) (batches b) _ y _ (fun i => q27 (q33.run (q40.run (q47.run (q55.run i))))) q99 q76 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K.V) (Input.loc z) _ i _ (fun i => q5 (q7.run (q13.run
        (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i))))))))) q100 (Rep.reidx q59 q55) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.1.2) (Input.Voices z b) _ s _ (fun i => q41 (q47.run (q55.run i))) q101
        (Rep.reidx (@Rep.reidx _ _ _ s q41 q42 q47) q55) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.1.1.2 ρ.2) (Input.Cmd z s) _ u _ q56 q102 q57 :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _
        (@charm._proof_1 z b y s u i) _ q103 :); have q105 := (@Transfer.Prog.models_push q55.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Mold ρ.1.1.1.2 ρ.1.1.2 ρ.1.2)
        (fun ρ => Mold ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.2) (scenes q63 b) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Mold ρ.1.1.1.2 ρ.1.1.2 ρ.1.2) (scenes q63 a)
        (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q10 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Shape ρ.1.2.g) q10
        (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q63) a.val) b.val) (charm x t i)) (charm y u i) (fun i =>
        ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))))⟩, some (q5 (q7.run (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))))⟩, q8 (q13.run (q19.run
        (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))⟩, q14 (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i))))))⟩, Kiln.glass (q20 (q26.run (q33.run (q40.run (q47.run (q55.run i)))))) (some (q5 (q7.run (q13.run (q19.run
        (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))))) (Kiln.melted (q34 (q40.run (q47.run (q55.run i)))) (q48 (q55.run i)) (q5 (q7.run (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i))))))))) 0)⟩) (fun i =>
        Kiln.glass (q27 (q33.run (q40.run (q47.run (q55.run i))))) (some (q5 (q7.run (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))))) (Kiln.melted (q41 (q47.run (q55.run i))) (q56 i) (q5 (q7.run (q13.run (q19.run
        (q26.run (q33.run (q40.run (q47.run (q55.run i))))))))) 0)) q98 q104 :); have q106 := (@Transfer.Prog.models_push q55.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Mold ρ.1.1.2 ρ.1.2 ρ.2)
        (fun ρ => Mold ρ.1.1.1.2 ρ.1.1.2 ρ.1.2) (scenes q63 (prod a b)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Mold ρ.1.1.2 ρ.1.2 ρ.2) (scenes q63 (prod a b)) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Shape ρ.1.2.g) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
        (fixed Frame) Transfer.Prog.empty z.f) q63) (prod a b).val) (charm (pair x y) (Input.stereo z t u) i)) (Scene.pair (charm x t i) (charm y u i)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run (q13.run (q19.run (q26.run (q33.run
        (q40.run (q47.run (q55.run i)))))))))⟩, some (q5 (q7.run (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))))⟩, Shape.prod (q8 (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))) (q14
        (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))⟩, Kiln.glass (Bundle.prod (q20 (q26.run (q33.run (q40.run (q47.run (q55.run i)))))) (q27 (q33.run (q40.run (q47.run (q55.run i)))))) (some (q5 (q7.run (q13.run (q19.run
        (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))))) (Kiln.melted (Voice.prod (q34 (q40.run (q47.run (q55.run i)))) (q41 (q47.run (q55.run i)))) (Frame.stereo (q2 (q4.run (q7.run (q13.run (q19.run (q26.run (q33.run (q40.run
        (q47.run (q55.run i)))))))))) (q48 (q55.run i)) (q56 i)) (q5 (q7.run (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i))))))))) 0)⟩) (fun i => Mold.pair (Kiln.glass (q20 (q26.run (q33.run (q40.run (q47.run
        (q55.run i)))))) (some (q5 (q7.run (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))))) (Kiln.melted (q34 (q40.run (q47.run (q55.run i)))) (q48 (q55.run i)) (q5 (q7.run (q13.run (q19.run (q26.run (q33.run
        (q40.run (q47.run (q55.run i))))))))) 0)) (Kiln.glass (q27 (q33.run (q40.run (q47.run (q55.run i))))) (some (q5 (q7.run (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i)))))))))) (Kiln.melted (q41 (q47.run
        (q55.run i))) (q56 i) (q5 (q7.run (q13.run (q19.run (q26.run (q33.run (q40.run (q47.run (q55.run i))))))))) 0))) q88 (Transfer.Prog.rep_read _ _ _ _ _ q89 _ q105) :); have q107 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Mold.Same ρ.1.2 ρ.2) _ _ q106 :); have q115 := (fun (q108 : ShelfModel.Sample) => let q109 := (q40.run (q47.run (q55.run q108)) :); let q110 := (q26.run (q33.run q109) :); let q111 := (q19.run q110 :); let q112 := (q13.run q111 :);
        let q113 := (q7.run q112 :); (@q0 (q2 (q4.run q113)) (q5 q113) (q8 q112) (q14 q111) (q20 q110) (q27 (q33.run q109)) (q34 q109) (q41 (q47.run (q55.run q108))) (q48 (q55.run q108)) (q56 q108) :) :); have q116 := (Transfer.finish
        (Scene.Same (charm (pair x y) (Input.stereo z t u) i) (Scene.pair (charm x t i) (charm y u i))) _ q107 q115 :); (Transfer.doneBase q55.stage _ q116 :) :); (Transfer.discharge _ _ (Input.Cmd z s) _ _ q54 q117 :) :);
        (Transfer.discharge _ _ (Input.Cmd z r) _ _ q46 q119 :) :); (Transfer.discharge _ _ (Input.Voices z b) _ _ q39 q121 :) :); (Transfer.discharge _ _ (Input.Voices z a) _ _ q32 q123 :) :); (Transfer.discharge _ _
        (batches b) _ _ q25 q125 :) :); (Transfer.discharge _ _ (batches a) _ _ q18 q126 :) :); (Transfer.discharge _ _ q10 _ _ q12 q127 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q128 :) :); (Transfer.discharge _ _ (Input.loc z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q130 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q132 :)
      exact Transfer.doneClose _ _ q134); clear x i r t molten_stereo s y h k u ht hu; intro capture i capture capture x y r s t u)
  refine ⟨x.prodView y,by rintro (_|_) <;> rfl,?_,fun _ => rfl⟩
  simp [Kiln.glass,Mold.pair,Block.prod,Kiln.melted,Frame.stereo]
  exact .refl _
