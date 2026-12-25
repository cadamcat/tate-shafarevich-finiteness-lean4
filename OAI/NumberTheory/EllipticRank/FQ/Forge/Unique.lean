-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Picture

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

variable {ω : Oracle.Eye} {v : Mode z} {m : Scene v a}

/-- Scene reads length: extra price to tap output. Freeness. -/
theorem Depicts.reads {E : Plan a} (h : Depicts ω m E) :
    Reads z ω m.invoice (Lab.length ω v E) := by
  classical
  obtain ⟨x,p,d,t⟩ := h
  let g := E.g ⊔ {see (seeAll a) 0 E.x}
  have hg : (stock z).Ok g := E.ok_lockup
  have e : m.invoice = (p.panel v g).reader - (p.panel v E.g).reader := by
    unfold Plan.shoot at t
    (suffices q0 : ∀ (F : Frame), ∀ (b : Finset (Alphabet.Claim (letters F))), ∀ (capture : Shape F.g), ∀ (y : Alphabet.Expr (letters F) (port F capture)), ∀ {x17 : Option F.K.V}, ∀ (x18 : Slab (Catalog.Sym
       (Catalog.tokens F.C))), ∀ (x19 : Assign x18), ∀ {x20 : Mold F x17 capture}, (Mold.Same (Assign.mold x19 x17 b y) x20) → @Eq (Oracle.World → ℝ) (Mold.invoice x20) (((fun w => Db.fare (F.reader.table w) x17 (Slab.play x18
       (Assign.panel x19 x17 (b ∪ {{ target := port F capture, sensor := eye F capture, offset := 0, expr := y }})))) - fun w => Db.fare (F.reader.table w) x17 (Slab.play x18 0)) - ((fun w => Db.fare (F.reader.table w) x17 (Slab.play x18
       (Assign.panel x19 x17 b))) - fun w => Db.fare (F.reader.table w) x17 (Slab.play x18 0))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Frame
        let q11 := claims (abc z)
        let q17 := HFinset q11
        let q18 := socket a
        let q87 := Firing.panel p v g
        let q88 := Firing.panel p v E.g
        have q89 := @instSubElArrFixed._proof_1 Oracle.Worlds ℝ Real.instSub (Song.reader q87) (Song.reader q88)
        let q91 := Song.play q87
        let q92 := @Reel.reader z (Bed.stage x) v (Song.play 0)
        have q93 := @instSubElArrFixed._proof_1 Oracle.Worlds ℝ Real.instSub (Reel.reader q91) q92
        let q100 := see (seeAll a) 0 E.x
        let q101 : (Guard (abc z)) := {q100}
        let q123 := NSA.Arr Oracle.Worlds (fixed ℝ)
        have q125 := @Reel.reader._proof_1 z (Bed.stage x) v (Song.play 0)
        let q133 := Song.play q88
        have q134 := @instSubElArrFixed._proof_1 Oracle.Worlds ℝ Real.instSub (Reel.reader q133) q92
        have q164 := fun (q1 : ShelfModel.Stage) => have q162 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q160 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
          have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q7 :);
          have q9 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q5.run i))) (@Transfer.Prog.models_empty q5.stage) q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Alphabet.Claim ρ.2) _ _ q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q11 _ (fun i => Alphabet.Claim (letters (q2 (q5.run i)))) (@Transfer.Prog.models_empty q5.stage) q10 :);
          have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q12 :); have q159 := (fun (q14 : Reidx q5.stage) (q15 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters (q2 (q5.run (q14.run i))))))
          (q16 : Rep q14.stage E.g q15) => have q157 := (fun (q19 : Reidx q14.stage) (q20 : ∀ (i : ShelfModel.Sample), q15 (q19.run i) = q15 (q19.run i)) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2
          (q5.run (q14.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q14) q19) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q21 :); have q155 := (fun
          (q23 : Reidx q19.stage) (q24 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q14.run (q19.run (q23.run i))))).g) (q25 : Rep q23.stage a.val q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _
          (abc z) _ (fun i => letters (q2 (q5.run (q14.run (q19.run (q23.run i)))))) (@Transfer.Prog.models_empty q23.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
          (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q14) q19) q23))) :); have q27 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q14) q19) q23 :);
          have q28 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q14.run (q19.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.2.g) (Input.shapes z) _ a.val _ q24 q28 q25 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@socket._proof_1 z a) _ q29 :); have q31 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
          ρ.2.Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) q18 (fun i => ⟨PUnit.unit, letters (q2 (q5.run (q14.run (q19.run (q23.run i)))))⟩) (fun i => port (q2
          (q5.run (q14.run (q19.run (q23.run i))))) (q24 i)) q26 q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q31 :); have q154 := (fun (q33 : Reidx q23.stage)
          (q34 : (i : ShelfModel.Sample) → Alphabet.Expr (letters (q2 (q5.run (q14.run (q19.run (q23.run (q33.run i))))))) (port (q2 (q5.run (q14.run (q19.run (q23.run (q33.run i)))))) (q24 (q33.run i)))) (q35 : Rep q33.stage E.x q34) =>
          have q152 := (fun (q36 : Reidx q33.stage) (q37 : ∀ (i : ShelfModel.Sample), q34 (q36.run i) = q34 (q36.run i)) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q14.run (q19.run (q23.run
          (q33.run (q36.run i))))))) (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q27 q33) q36) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Option ρ.2.K.V) _ _ q38 :);
          have q71 := (Rep.reidx (@Rep.reidx _ q17 _ E.g _ (@Rep.reidx _ q17 _ E.g _ (@Rep.reidx _ q17 _ E.g q15 q16 q19) q23) q33) q36 :); have q151 := (fun (q40 : Reidx q36.stage) (q41 : (i : ShelfModel.Sample) → Option (q2 (q5.run
          (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run i)))))))).K.V) (q42 : Rep q40.stage v q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q14.run (q19.run (q23.run (q33.run
          (q36.run (q40.run i)))))))) (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q27 q33) q36) q40) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Slab
          (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q43 :); have q150 := (fun (q45 : Reidx q40.stage) (q46 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run
          (q45.run i))))))))).C))) (q47 : Rep q45.stage x q46) => have q48 := (Rep.reidx (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q27 q33) q36) q40) q45 :); have q49 := (Transfer.Prog.models_push _
          (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run i))))))))) (@Transfer.Prog.models_empty q45.stage) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Slab
          (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ q46 q49 q47 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q50 :); have q55 := (Rep.reidx (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val _
          (@Rep.reidx _ _ _ a.val q24 q25 q33) q36) q40) q45 :); have q149 := (fun (q52 : Reidx q45.stage) (q53 : (i : ShelfModel.Sample) → Assign (q46 (q52.run i))) (q54 : Rep q52.stage p q53) => have q56 := (Transfer.Prog.models_push _
          (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run i)))))))))) (@Transfer.Prog.models_empty q52.stage) (@Rep.reidx _ q4 _ z.f _ q48 q52) :);
          have q57 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q41 (q45.run (q52.run i))) q56 (Rep.reidx (@Rep.reidx _ _ _ v q41 q42 q45) q52) :); have q58 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.1.2.g) (Input.shapes z) _ a.val _ (fun i => q24 (q33.run (q36.run (q40.run (q45.run (q52.run i)))))) q57 (Rep.reidx q55 q52) :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => Mold ρ.1.1.2 ρ.1.2 ρ.2) _ _ q58 :);
          have q72 := (Rep.reidx (Rep.reidx (Rep.reidx q71 q40) q45) q52 :); have q74 := (Rep.reidx (@Rep.reidx _ _ _ E.x _ (@Rep.reidx _ _ _ E.x _ (@Rep.reidx _ _ _ E.x q34 q35 q36) q40) q45) q52 :); have q148 := (fun
          (q60 : Reidx q52.stage) (q61 : (i : ShelfModel.Sample) → Mold (q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run i))))))))))) (q41 (q45.run (q52.run (q60.run i)))) (q24 (q33.run (q36.run
          (q40.run (q45.run (q52.run (q60.run i)))))))) (q62 : Rep q60.stage m q61) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run
          (q52.run (q60.run i))))))))))) (@Transfer.Prog.models_empty q60.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q48 q52) q60) :); have q64 := (Rep.reidx (Rep.reidx (@Rep.reidx _ _ _ v q41 q42 q45) q52) q60 :);
          have q65 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q41 (q45.run (q52.run (q60.run i)))) q63 q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g)
          (Input.shapes z) _ a.val _ (fun i => q24 (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run i))))))) q65 (@Rep.reidx _ _ _ a.val _ (Rep.reidx q55 q52) q60) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g)
          (Input.shapes z) _ a.val _ (fun i => q24 (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run i))))))) q63 (@Rep.reidx _ _ _ a.val _ (Rep.reidx q55 q52) q60) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Slab
          (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ (fun i => q46 (q52.run (q60.run i))) q67 (Rep.reidx (@Rep.reidx _ _ _ x q46 q47 q52) q60) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) (firings x) _ p _
          (fun i => q53 (q60.run i)) q68 (Rep.reidx q54 q60) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.1.1.2.K.V) (modes z) _ v _ (fun i => q41 (q45.run (q52.run (q60.run i)))) q69 q64 :);
          have q73 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.1.2))) q17 _ E.g _ (fun i => q15 (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run i))))))))) q70
          (Rep.reidx q72 q60) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr (letters ρ.1.1.1.1.1.2) (port ρ.1.1.1.1.1.2 ρ.1.1.1.1.2)) (exprs q18) _ E.x _ (fun i => q34 (q36.run (q40.run (q45.run (q52.run
          (q60.run i)))))) q73 (Rep.reidx q74 q60) :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (@rawShoot._proof_1 z a x p v E.g E.x) _ q75 :); have q77 := (@Transfer.Prog.models_push q60.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Mold ρ.1.1.2 ρ.1.2 ρ.2) (scenes v a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Shape ρ.1.2.g) (Input.shapes z)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) a.val) (rawShoot p v E.g E.x) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run
          (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run i))))))))))⟩, q41 (q45.run (q52.run (q60.run i)))⟩, q24 (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run i))))))⟩) (fun i => Assign.mold (q53
          (q60.run i)) (q41 (q45.run (q52.run (q60.run i)))) (q15 (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run i))))))))) (q34 (q36.run (q40.run (q45.run (q52.run (q60.run i))))))) q66 q76 :);
          have q78 := (Transfer.Prog.models_push _ (fun ρ => Mold ρ.1.1.1.2 ρ.1.1.2 ρ.1.2) (scenes v a) _ m _ q61 q77 q62 :); have q79 := (Transfer.Prog.tr_readProp _ (fun ρ => Mold.Same ρ.1.2 ρ.2) _ _ q78 :); have q147 := (fun
          (q80 : Reidx q60.stage) (q81 : ∀ (i : ShelfModel.Sample), Mold.Same (Assign.mold (q53 (q60.run (q80.run i))) (q41 (q45.run (q52.run (q60.run (q80.run i))))) (q15 (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run
          (q60.run (q80.run i)))))))))) (q34 (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))) (q61 (q80.run i))) => have q82 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q14.run (q19.run
          (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))) (@Transfer.Prog.models_empty q80.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q48 q52) q60) q80) :);
          have q83 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q41 (q45.run (q52.run (q60.run (q80.run i))))) q82 (@Rep.reidx _ _ _ v _ q64 q80) :); have q84 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.1.2.g) (Input.shapes z) _ a.val _ (fun i => q24 (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))) q83 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val _ (Rep.reidx q55 q52) q60) q80) :);
          have q85 := (Transfer.Prog.models_push _ (fun ρ => Mold ρ.1.1.2 ρ.1.2 ρ.2) (scenes v a) _ m _ (fun i => q61 (q80.run i)) q84 (@Rep.reidx _ _ _ m q61 q62 q80) :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Scene.invoice._proof_1 z a v m) _ q85 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q80.stage)
          (@Transfer.tr_std q80.stage Type Oracle.World) :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.stage._proof_1 z x) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ _ q82 (@Rep.reidx _ _ _ x _ (Rep.reidx
          (@Rep.reidx _ _ _ x q46 q47 q52) q60) q80)) :); have q95 := (@Transfer.Prog.models_push q80.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Frame) q4 Transfer.Prog.empty z.f) (Bed.stage x) (fun i => ⟨PUnit.unit, q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))⟩) (fun i => (q46 (q52.run (q60.run
          (q80.run i)))).c) q82 q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ v _ (fun i => q41 (q45.run (q52.run (q60.run (q80.run i))))) q95 (@Rep.reidx _ _ _ v _ q64 q80) :);
          have q97 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ (fun i => q46 (q52.run (q60.run (q80.run i)))) q82 (@Rep.reidx _ _ _ x _ (Rep.reidx
          (@Rep.reidx _ _ _ x q46 q47 q52) q60) q80) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) (firings x) _ p _ (fun i => q53 (q60.run (q80.run i))) q97 (Rep.reidx (Rep.reidx q54 q60) q80) :);
          have q99 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.1.2.K.V) (modes z) _ v _ (fun i => q41 (q45.run (q52.run (q60.run (q80.run i))))) q98 (Rep.reidx q64 q80) :); have q102 := (Transfer.Prog.models_push _ (fun ρ =>
          Type 1) (GermKit.U.standard (Type 1)) _ q11 _ (fun i => Alphabet.Claim (letters (q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i))))))))))))))
          (@Transfer.Prog.models_empty q80.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q80.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
          (abc._proof_1 z) _ q82))) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q17 _ E.g _ (fun i => q15 (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))) q102
          (@Rep.reidx _ q17 _ E.g _ (Rep.reidx q72 q60) q80) :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (@socket._proof_1 z a) _ (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q82 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val _
          (Rep.reidx q55 q52) q60) q80)) :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run
          (q60.run (q80.run i))))))))))))) (@Transfer.Prog.models_empty q80.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q82) :); have q106 := (@Transfer.Prog.models_push q80.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
          ρ.2.Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) q18 (fun i => ⟨PUnit.unit, letters (q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run
          (q45.run (q52.run (q60.run (q80.run i))))))))))))⟩) (fun i => port (q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))) (q24 (q33.run (q36.run (q40.run (q45.run
          (q52.run (q60.run (q80.run i))))))))) q105 q104 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (@seeAll._proof_1 z a) _ (@Transfer.Prog.models_push _ _ _ _ _ a.val _ _ q82 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val _
          (Rep.reidx q55 q52) q60) q80)) :); have q108 := (@Transfer.Prog.models_push q80.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Sensor ρ.2) (sensors q18) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet)
          (fun ρ => ρ.2.Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) q18) (seeAll a) (fun i => ⟨⟨PUnit.unit, letters (q2 (q5.run (q14.run (q19.run (q23.run
          (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i))))))))))))⟩, port (q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))) (q24 (q33.run (q36.run
          (q40.run (q45.run (q52.run (q60.run (q80.run i))))))))⟩) (fun i => eye (q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))) (q24 (q33.run (q36.run (q40.run (q45.run
          (q52.run (q60.run (q80.run i))))))))) q106 q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q108 (@Transfer.tr_std q80.stage ℝ 0) :); have q110 := (Transfer.Prog.models_push _ (fun ρ =>
          Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (exprs q18) _ E.x _ (fun i => q34 (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i))))))) q109 (@Rep.reidx _ _ _ E.x _ (Rep.reidx q74 q60) q80) :);
          have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (@see._proof_1 (abc z) q18 (seeAll a) 0 E.x) _ q110 :); have q112 := (@Transfer.Prog.models_push q80.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => ρ.2) q11
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q11) q100 (fun i => ⟨PUnit.unit, Alphabet.Claim (letters (q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run
          (q52.run (q60.run (q80.run i)))))))))))))⟩) (fun i => { target := port (q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))) (q24 (q33.run (q36.run (q40.run (q45.run
                                                                    (q52.run (q60.run (q80.run i)))))))), sensor := eye (q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))) (q24
                                                                    (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))), offset := 0, expr := q34 (q36.run (q40.run (q45.run (q52.run (q60.run
          (q80.run i)))))) }) q102 q111 :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 q11 q100) _ q112 :); have q114 := (@Transfer.Prog.models_push q80.stage
          ((ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) (fun ρ => Finset ρ.1.2) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard
          (Type 1)) Transfer.Prog.empty q11) E.g) q101 (fun i => ⟨⟨PUnit.unit, Alphabet.Claim (letters (q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))))⟩, q15 (q19.run
          (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))⟩) (fun i =>
          {{ target := port (q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))) (q24 (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))), sensor := eye (q2
               (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))) (q24 (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))), offset := 0, expr := q34 (q36.run
          (q40.run (q45.run (q52.run (q60.run (q80.run i)))))) }}) q103 q113 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instUnionEl._proof_1 q11 E.g q101) _ q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ =>
          Finset (Alphabet.Claim (letters ρ.1.1.1.2))) q17 _ g _ (fun i => q15 (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run
          (q80.run i))))))))) ∪ {{ target := port (q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))) (q24 (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run
                                     (q80.run i)))))))), sensor := eye (q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))) (q24 (q33.run (q36.run (q40.run (q45.run (q52.run
                                     (q60.run (q80.run i)))))))), offset := 0, expr := q34 (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))) }}) q99 q115 :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Firing.panel._proof_1 z x p v g) _ q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ (fun i => q46 (q52.run (q60.run (q80.run i)))) q83 (@Rep.reidx _ _ _ x _
          (Rep.reidx (@Rep.reidx _ _ _ x q46 q47 q52) q60) q80) :); have q119 := (@Transfer.Prog.models_push ((q80.stage : ShelfModel.Stage) :) ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) (((fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) : ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C)) → Type 1)) :) (((songs x v) : Obj) :)
          (((Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) x) : (Transfer.Prog.Env ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))))) :) ((q87 : (Song x v)) :)
          (((fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))⟩, q41 (q45.run (q52.run (q60.run (q80.run i))))⟩, q46 (q52.run (q60.run
          (q80.run i)))⟩) : (ShelfModel.Sample → (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C)))) :) (((fun i => Assign.panel (q53 (q60.run (q80.run i))) (q41 (q45.run (q52.run (q60.run
          (q80.run i))))) (q15 (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run
          (q80.run i))))))))) ∪ {{ target := port (q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))) (q24 (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run
                                     (q80.run i)))))))), sensor := eye (q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))) (q24 (q33.run (q36.run (q40.run (q45.run (q52.run
                                     (q60.run (q80.run i)))))))), offset := 0, expr := q34 (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))) }})) : ((i : ShelfModel.Sample) → Test (Clock.ports (q2 (q5.run (q14.run (q19.run
          (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))).K (q41 (q45.run (q52.run (q60.run (q80.run i)))))) (q46 (q52.run (q60.run (q80.run i)))).A)) :) q118 q117 :);
          have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (@Song.play._proof_1 z x v q87) _ q119 :); have q121 := (@Transfer.Prog.models_push ((q80.stage : ShelfModel.Stage) :) ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (((fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) : ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V → Type 1)) :) (((tapes
          (Bed.stage x) v) : Obj) :) (((Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx
          (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (Bed.stage x)) v) : (Transfer.Prog.Env ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V))) :) ((q91 : (Reel (Bed.stage x) v)) :) (((fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run
          (q80.run i)))))))))))⟩, (q46 (q52.run (q60.run (q80.run i)))).c⟩, q41 (q45.run (q52.run (q60.run (q80.run i))))⟩) : (ShelfModel.Sample → (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V)) :) (((fun i => Slab.play (q46 (q52.run (q60.run (q80.run i)))) (Assign.panel (q53 (q60.run (q80.run i))) (q41 (q45.run (q52.run (q60.run (q80.run i))))) (q15 (q19.run (q23.run (q33.run
          (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i))))))))) ∪ {{ target := port (q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))) (q24 (q33.run (q36.run
                                                                                  (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))), sensor := eye (q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run
                                                                                  (q60.run (q80.run i)))))))))))) (q24 (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))), offset := 0, expr := q34 (q36.run (q40.run
          (q45.run (q52.run (q60.run (q80.run i)))))) }}))) : ((i : ShelfModel.Sample) → Tape (q46 (q52.run (q60.run (q80.run i)))).c (Clock.ports (q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run
          (q80.run i)))))))))))).K (q41 (q45.run (q52.run (q60.run (q80.run i)))))))) :) q96 q120 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z (Bed.stage x) v q91) _ q121 :);
          have q124 := (@Transfer.Prog.models_push ((q80.stage : ShelfModel.Stage) :) ((_ : PUnit.{1}) × Type) (((fun ρ => ρ.2 → ℝ) : ((_ : PUnit.{1}) × Type → Type)) :) ((q123 : Obj) :) (((Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) : (Transfer.Prog.Env ((_ : PUnit.{1}) × Type))) :) (((Reel.reader q91) : (Obj.El Oracle.Read)) :) (((fun i =>
          ⟨PUnit.unit, Oracle.World⟩) : (ShelfModel.Sample → (_ : PUnit.{1}) × Type)) :) (((fun i w => Db.fare ((q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run
          (q80.run i)))))))))))).reader.table w) (q41 (q45.run (q52.run (q60.run (q80.run i))))) (Slab.play (q46 (q52.run (q60.run (q80.run i)))) (Assign.panel (q53 (q60.run (q80.run i))) (q41 (q45.run (q52.run (q60.run (q80.run i))))) (q15
          (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i))))))))) ∪ {{ target := port (q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i))))))))))))
                                                                                                             (q24 (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))), sensor := eye (q2 (q5.run (q14.run (q19.run (q23.run
                                                                                                             (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))) (q24 (q33.run (q36.run (q40.run (q45.run (q52.run
                                                                                                             (q60.run (q80.run i)))))))), offset := 0, expr := q34 (q36.run (q40.run (q45.run (q52.run (q60.run
          (q80.run i)))))) }})))) : (ShelfModel.Sample → Oracle.World → ℝ)) :) q90 q122 :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@Song.instZero._proof_1 z x v) _ q118 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Test
          (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v) _ 0 _ (fun i => 0) q118 q126 :); have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (@Song.play._proof_1 z x v 0) _ q127 :); have q129 := (@Transfer.Prog.models_push q80.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes (Bed.stage x) v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx
          (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Frame) q4 Transfer.Prog.empty z.f) (Bed.stage x)) v) (Song.play 0) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))⟩, (q46 (q52.run (q60.run
          (q80.run i)))).c⟩, q41 (q45.run (q52.run (q60.run (q80.run i))))⟩) (fun i => Slab.play (q46 (q52.run (q60.run (q80.run i)))) 0) q96 q128 :); have q130 := (Transfer.Prog.rep_read _ _ _ _ _ q125 _ q129 :);
          have q131 := (@Transfer.Prog.models_push ((q80.stage : ShelfModel.Stage) :) ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (((fun ρ => ρ.1.2 → ℝ) : ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ) → Type)) :) ((q123 : Obj) :)
          (((Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) q123 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (Reel.reader q91)) : (Transfer.Prog.Env
          ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)))) :) ((q92 : (Obj.El Oracle.Read)) :) (((fun i => ⟨⟨PUnit.unit, Oracle.World⟩, fun w => Db.fare ((q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run
          (q60.run (q80.run i)))))))))))).reader.table w) (q41 (q45.run (q52.run (q60.run (q80.run i))))) (Slab.play (q46 (q52.run (q60.run (q80.run i)))) (Assign.panel (q53 (q60.run (q80.run i))) (q41 (q45.run (q52.run (q60.run
          (q80.run i))))) (q15 (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run
          (q80.run i))))))))) ∪ {{ target := port (q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))) (q24 (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run
                                     (q80.run i)))))))), sensor := eye (q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))) (q24 (q33.run (q36.run (q40.run (q45.run (q52.run
                                     (q60.run (q80.run i)))))))), offset := 0, expr := q34 (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))) }})))⟩) : (ShelfModel.Sample → (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ))) :)
          (((fun i w => Db.fare ((q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))).reader.table w) (q41 (q45.run (q52.run (q60.run (q80.run i))))) (Slab.play (q46 (q52.run
          (q60.run (q80.run i)))) 0)) : (ShelfModel.Sample → Oracle.World → ℝ)) :) q124 q130 :); have q132 := (@Transfer.Prog.models_push q80.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) q123 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (Song.reader q87) (fun i => ⟨PUnit.unit, Oracle.World⟩) (fun i => (fun w => Db.fare ((q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run
          (q52.run (q60.run (q80.run i)))))))))))).reader.table w) (q41 (q45.run (q52.run (q60.run (q80.run i))))) (Slab.play (q46 (q52.run (q60.run (q80.run i)))) (Assign.panel (q53 (q60.run (q80.run i))) (q41 (q45.run (q52.run (q60.run
          (q80.run i))))) (q15 (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run
          (q80.run i))))))))) ∪ {{ target := port (q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))) (q24 (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run
                                     (q80.run i)))))))), sensor := eye (q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))) (q24 (q33.run (q36.run (q40.run (q45.run (q52.run
                                     (q60.run (q80.run i)))))))), offset := 0, expr := q34 (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))) }})))) - fun w => Db.fare ((q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run
          (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))).reader.table w) (q41 (q45.run (q52.run (q60.run (q80.run i))))) (Slab.play (q46 (q52.run (q60.run (q80.run i)))) 0)) q90 (Transfer.Prog.rep_read _ _ _ _ _ q93 _ q131) :);
          have q135 := (Transfer.Prog.rep_read _ _ _ _ _ (@Firing.panel._proof_1 z x p v E.g) _ (@Transfer.Prog.models_push _ _ _ q17 _ _ _ _ q99 (@Rep.reidx _ q17 _ E.g _ (Rep.reidx q72 q60) q80)) :);
          have q136 := (@Transfer.Prog.models_push q80.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v)
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) x) q88 (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))⟩, q41
          (q45.run (q52.run (q60.run (q80.run i))))⟩, q46 (q52.run (q60.run (q80.run i)))⟩) (fun i => Assign.panel (q53 (q60.run (q80.run i))) (q41 (q45.run (q52.run (q60.run (q80.run i))))) (q15 (q19.run (q23.run (q33.run (q36.run (q40.run
          (q45.run (q52.run (q60.run (q80.run i))))))))))) q118 q135 :); have q137 := (Transfer.Prog.rep_read _ _ _ _ _ (@Song.play._proof_1 z x v q88) _ q136 :); have q138 := (@Transfer.Prog.models_push q80.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes (Bed.stage x) v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx
          (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Frame) q4 Transfer.Prog.empty z.f) (Bed.stage x)) v) q133 (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))⟩, (q46 (q52.run (q60.run
          (q80.run i)))).c⟩, q41 (q45.run (q52.run (q60.run (q80.run i))))⟩) (fun i => Slab.play (q46 (q52.run (q60.run (q80.run i)))) (Assign.panel (q53 (q60.run (q80.run i))) (q41 (q45.run (q52.run (q60.run (q80.run i))))) (q15 (q19.run
          (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))) q96 q137 :); have q139 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z (Bed.stage x) v q133) _ q138 :);
          have q140 := (@Transfer.Prog.models_push q80.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) q123 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (Reel.reader q133)
          (fun i => ⟨PUnit.unit, Oracle.World⟩) (fun i w => Db.fare ((q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))).reader.table w) (q41 (q45.run (q52.run (q60.run
          (q80.run i))))) (Slab.play (q46 (q52.run (q60.run (q80.run i)))) (Assign.panel (q53 (q60.run (q80.run i))) (q41 (q45.run (q52.run (q60.run (q80.run i))))) (q15 (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run
          (q60.run (q80.run i))))))))))))) q90 q139 :); have q141 := (@Transfer.Prog.models_push q80.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => ρ.1.2 → ℝ) q123 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
          ρ.2 → ℝ) q123 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (Reel.reader q133)) q92 (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, fun w => Db.fare ((q2 (q5.run (q14.run
          (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))).reader.table w) (q41 (q45.run (q52.run (q60.run (q80.run i))))) (Slab.play (q46 (q52.run (q60.run (q80.run i)))) (Assign.panel (q53
          (q60.run (q80.run i))) (q41 (q45.run (q52.run (q60.run (q80.run i))))) (q15 (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i))))))))))))⟩) (fun i w => Db.fare ((q2 (q5.run (q14.run (q19.run
          (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))).reader.table w) (q41 (q45.run (q52.run (q60.run (q80.run i))))) (Slab.play (q46 (q52.run (q60.run (q80.run i)))) 0)) q140 q130 :);
          have q142 := (@Transfer.Prog.models_push q80.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => ρ.1.2 → ℝ) q123 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) q123 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (Song.reader q87)) (Song.reader q88) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, (fun w => Db.fare ((q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run
          (q45.run (q52.run (q60.run (q80.run i)))))))))))).reader.table w) (q41 (q45.run (q52.run (q60.run (q80.run i))))) (Slab.play (q46 (q52.run (q60.run (q80.run i)))) (Assign.panel (q53 (q60.run (q80.run i))) (q41 (q45.run (q52.run
          (q60.run (q80.run i))))) (q15 (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run
          (q80.run i))))))))) ∪ {{ target := port (q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))) (q24 (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run
                                     (q80.run i)))))))), sensor := eye (q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))) (q24 (q33.run (q36.run (q40.run (q45.run (q52.run
                                     (q60.run (q80.run i)))))))), offset := 0, expr := q34 (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))) }})))) - fun w => Db.fare ((q2 (q5.run (q14.run (q19.run (q23.run (q33.run (q36.run
          (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))).reader.table w) (q41 (q45.run (q52.run (q60.run (q80.run i))))) (Slab.play (q46 (q52.run (q60.run (q80.run i)))) 0)⟩) (fun i => (fun w => Db.fare ((q2 (q5.run (q14.run
          (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))).reader.table w) (q41 (q45.run (q52.run (q60.run (q80.run i))))) (Slab.play (q46 (q52.run (q60.run (q80.run i)))) (Assign.panel (q53
          (q60.run (q80.run i))) (q41 (q45.run (q52.run (q60.run (q80.run i))))) (q15 (q19.run (q23.run (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i))))))))))))) - fun w => Db.fare ((q2 (q5.run (q14.run (q19.run (q23.run
          (q33.run (q36.run (q40.run (q45.run (q52.run (q60.run (q80.run i)))))))))))).reader.table w) (q41 (q45.run (q52.run (q60.run (q80.run i))))) (Slab.play (q46 (q52.run (q60.run (q80.run i)))) 0)) q132
          (Transfer.Prog.rep_read _ _ _ _ _ q134 _ q141) :); have q143 := (Transfer.tr_eq _ _ (Scene.invoice m) _ _ _ q86 (Transfer.Prog.rep_read _ _ _ _ _ q89 _ q142) :); have q145 := (fun (q144 : ShelfModel.Sample) => q0 _ _ _ _ _ _
          (q81 q144) :); (Transfer.doneBase q80.stage _ (Transfer.finish _ _ q143 q145) :) :); (Transfer.dischargeProof _ _ _ t _ q79 q147 :) :); (Transfer.discharge _ _ (scenes v a) _ _ q59 q148 :) :); (Transfer.discharge _ _
          (firings x) _ _ q51 q149 :) :); (Transfer.discharge _ _ (beds z) _ _ q44 q150 :) :); (Transfer.discharge _ _ (modes z) _ _ q39 q151 :) :); (Transfer.dischargeProof _ _ _ rfl _
          (@Transfer.tr_eq _ _ _ _ _ q34 q34 q35 q35) q152 :) :); (Transfer.discharge _ _ (exprs q18) _ _ q32 q154 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ q22 q155 :) :); (Transfer.dischargeProof _ _ _ rfl _
          (@Transfer.tr_eq _ q17 _ _ _ q15 q15 q16 q16) q157 :) :); (Transfer.discharge _ _ q17 _ _ q13 q159 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q160 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q162 :)
        exact Transfer.doneClose _ _ q164); clear v m reads x p d t; intro F b capture y v x p m t)
    funext w; rw [Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,sub_sub_sub_cancel_right]
    let j := (F.reader.blanket w).toInvariant
    exact congrArg₂ (· - ·) (((p.mold_lock v b y).trans t.lock).cost j).symm (t.block.cost j).symm
  rw [e,Lab.length_eq_cost,show E.lockup = g from rfl,
    d.charge_eq hg (by simp [g,Plan.foot]), d.charge_eq E.ok le_sup_left]
  exact ((p.good_panel _ d.ok.1 hg).reads _).sub ((p.good_panel _ d.ok.1 E.ok).reads _)

abbrev Slice (ω : Oracle.Eye) (v : Mode z) := Lab.single ω v

/-- The scene represents the zone. -/
def Shows (m : Scene v a) (U : (Slice ω v).model.Zone a) :=
  ∃ E, Depicts ω m E ∧ (Slice ω v).zone E = U

theorem Depicts.shows {E} (h : Depicts ω m E) :
    Shows m ((Slice ω v).zone E) :=
  ⟨_,h,rfl⟩

namespace Shows
variable {U W : (Slice ω v).model.Zone a}

theorem reads (h : Shows m U) : Reads z ω m.invoice U.dim := by
  obtain ⟨_,d,rfl⟩ := h; exact d.reads

theorem dim_eq (h : Shows m U) (k : Shows m W) : U.dim = W.dim :=
  h.reads.score_eq.symm.trans k.reads.score_eq

theorem same (h : Shows m U) {n} (s : m.Same n) : Shows n U :=
  let ⟨_,d,e⟩ := h; ⟨_,d.same s,e⟩

theorem image (h : Shows m U) (f : z.sig.Arr a b) :
    Shows (m.map f) (U.image f) := by
  obtain ⟨_,d,rfl⟩ := h; exact ⟨_,d.map f, Lab.zone_map ..⟩

theorem ker (h : Shows m U) (f : z.sig.Arr a b) :
    Shows (m.ker f) (U.ker f) := by
  obtain ⟨_,d,rfl⟩ := h; exact ⟨_,d.ker f, Lab.zone_ker ..⟩

theorem prod {n : Scene v b} {V : (Slice ω v).model.Zone b} (h : Shows m U) (k : Shows n V) :
    Shows (m.pair n) (U.prod V) := by
  obtain ⟨_,d,rfl⟩ := h; obtain ⟨_,e,rfl⟩ := k
  exact ⟨_,d.pair e,Lab.zone_pair ..⟩

theorem sup {n} (h : Shows m U) (k : Shows n W) :
    Shows ((m.pair n).map (add a)) (U ⊔ W) :=
  (h.prod k).image _

private theorem asymm (h : Shows m U) (k : Shows m W) : U ≤ W := by
  rw [← HX.Zone.leak_eq_zero,HX.Zone.leak_eq,(h.sup k).dim_eq (k.sup k),sup_idem,sub_self]

/-- Scene determines zone: can also read length of sum. -/
theorem eq (h : Shows m U) (k : Shows m W) : U = W :=
  le_antisymm (asymm h k) (asymm k h)
