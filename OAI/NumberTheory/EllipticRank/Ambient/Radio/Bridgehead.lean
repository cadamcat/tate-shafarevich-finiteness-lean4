-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Radio.Relay
public import OAI.NumberTheory.EllipticRank.Ambient.Marina.Mayday

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg

namespace Run
variable (z : Run)

set_option maxHeartbeats 4000000 in
def Relay {R S : z.feed.sig.Wire} {r : z.Horn R} {s : z.Horn S}
    (f : z.Via R S) (a : z.Call r) (b : z.Call s) :=
  Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Shape (Production.frame (delta% (delta% ρ.1).2)).g) × Voice (delta% (delta% ρ.1).2)) × Voice
    (delta% (delta% ρ.1).2)) × Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) × Frame.Cmd (Production.frame (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2))
    (delta% (delta% (delta% ρ.1).1).2)) × Frame.Cmd (Production.frame (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Production.Relay
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
    ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Shape (Production.frame (delta% (delta% ρ.1).2)).g) × Voice (delta% (delta% ρ.1).2)) × Voice (delta% (delta% ρ.1).2)) × Shape.Hom
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) × Frame.Cmd (Production.frame (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Frame.Cmd
    (Production.frame (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2)) (Call z s) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
    (Production.frame (delta% ρ.2)).g) × Shape (Production.frame (delta% (delta% ρ.1).2)).g) × Voice (delta% (delta% ρ.1).2)) × Voice (delta% (delta% ρ.1).2)) × Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2)
    (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Frame.Cmd (Production.frame (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2)) (Call z r) (Transfer.Prog.push
    ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Shape (Production.frame (delta% (delta% ρ.1).2)).g) × Voice (delta% (delta% ρ.1).2)) × Voice (delta% (delta% ρ.1).2)) (fun ρ => Shape.Hom
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (Input.Map (feed z) R S) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Shape
    (Production.frame (delta% (delta% ρ.1).2)).g) × Voice (delta% (delta% ρ.1).2)) (fun ρ => Voice (delta% (delta% ρ.1).2)) (Horn z S) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame
    (delta% ρ.2)).g) × Shape (Production.frame (delta% (delta% ρ.1).2)).g) (fun ρ => Voice (delta% (delta% ρ.1).2)) (Horn z R) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) (fun ρ =>
    Shape (Production.frame (delta% (delta% ρ.1).2)).g) (Input.shapes (feed z)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame (delta% ρ.2)).g) (Input.shapes (feed z))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) (delta% R.1)) (delta% S.1)) r) s) f) a) b)

/-- A hot session carries a feed, horn and pin. -/
structure Session (p : HPrime) (o : Obs z.G) where
  port : z.feed.sig.Wire
  load : z.Pool port
  horn : z.Horn port
  cued : z.Cued load horn
  pin : z.H.Pin o port
  mem : pin ∈ₕ z.flood p load

section
variable {R S T : z.feed.sig.Wire} {r : z.Horn R} {s : z.Horn S} {q : z.Horn T}

set_option maxHeartbeats 4000000 in
lemma relay_id (a : z.Call r) : z.Relay (Knobs.id (K := z.feed.knobs) _) a a := by
  (suffices q0 : ∀ (P : Production) (capture : Shape (Production.frame P).g) {r : Voice capture} (a : Frame.Cmd (Production.frame P) r), Production.Relay P LinearMap.id a a from (by
      set_option backward.isDefEq.respectTransparency false in
      have q6 := frameOf._proof_1 ((Playhouse.showing z.toPlayhouse z.v).p)
      let q13 := Input.shapes (feed z)
      have q54 := fun (q1 : ShelfModel.Stage) => have q52 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q50 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q7 := (Transfer.Prog.rep_read _ _ _ _ _ q6 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ _ q2 q3 q4)) :); have q8 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q8 :); have q49 := (fun
        (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q4.run (q10.run i)))).g) (q12 : Rep q10.stage R.val q11) => have q14 := (Transfer.Prog.rep_read _ _ _ _ _ q6 _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q10.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q4) q10)) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i =>
        Production.frame (q2 (q4.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q13 _ R.val _ q11 q15 q12 :); have q17 := (Transfer.Prog.rep_readType _
        (fun ρ => Voice ρ.2) _ _ q16 :); have q48 := (fun (q18 : Reidx q10.stage) (q19 : (i : ShelfModel.Sample) → Voice (q11 (q18.run i))) (q20 : Rep q18.stage r q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Production)
        (fixed Production) _ ((Playhouse.showing z.toPlayhouse z.v).p) _ (fun i => q2 (q4.run (q10.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q18) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run (q10.run (q18.run i))))) (@Transfer.Prog.models_empty q18.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q21) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q13 _ R.val _ (fun i => q11 (q18.run i)) q22 (@Rep.reidx _ q13 _ R.val q11 q12 q18) :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Input.Voices (feed z) R) _ r _ q19 q23 q20 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q24 :); have q47 := (fun
        (q26 : Reidx q18.stage) (q27 : (i : ShelfModel.Sample) → Frame.Cmd (Production.frame (q2 (q4.run (q10.run (q18.run (q26.run i)))))) (q19 (q26.run i))) (q28 : Rep q26.stage a q27) => have q29 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q10) q18) q26 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q10.run (q18.run (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q29 :);
        have q31 := (Rep.reidx (@Rep.reidx _ q13 _ R.val q11 q12 q18) q26 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q13 _ R.val _ (fun i => q11 (q18.run (q26.run i))) q30 q31 :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.2).g) q13 _ R.val _ (fun i => q11 (q18.run (q26.run i))) q32 q31 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Horn z R) _ r _
        (fun i => q19 (q26.run i)) q33 (Rep.reidx q20 q26) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Horn z R) _ r _ (fun i => q19 (q26.run i)) q34 (Rep.reidx q20 q26) :); have q36 := (Transfer.Prog.models_push _
        (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run (q10.run (q18.run (q26.run i)))))) (@Transfer.Prog.models_empty q26.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q6 _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q26.stage) q29)) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q13 _ R.val _ (fun i => q11 (q18.run (q26.run i))) q36 q31 :);
        have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_1 (feed z) R) _ q37 :); have q39 := (@Transfer.Prog.models_push q26.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape
        (Production.frame ρ.1.2).g) × Voice ρ.1.2) × Voice ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map (feed z) R R) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape
        (Production.frame ρ.1.2).g) × Voice ρ.1.2) (fun ρ => Voice ρ.1.2) (Horn z R) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) (fun ρ => Voice ρ.1.2)
        (Horn z R) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Shape (Production.frame ρ.1.2).g) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
        (Production.frame ρ.2).g) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) R.val) R.val) r) r) (Knobs.id R) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q18.run
        (q26.run i))))⟩, q11 (q18.run (q26.run i))⟩, q11 (q18.run (q26.run i))⟩, q19 (q26.run i)⟩, q19 (q26.run i)⟩) (fun i => LinearMap.id) q35 q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd
        (Production.frame ρ.1.1.1.1.1.2) ρ.1.1.2) (Call z r) _ a _ q27 q39 q28 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd (Production.frame ρ.1.1.1.1.1.1.2) ρ.1.1.2) (Call z r) _ a _ q27 q40 q28 :);
        have q42 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Relay ρ.1.1.1.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q41 :); have q45 := (fun (q43 : ShelfModel.Sample) => @q0 (q2 (q4.run (q10.run (q18.run (q26.run q43))))) (q11 (q18.run
        (q26.run q43))) (q19 (q26.run q43)) (q27 q43) :); have q46 := (Transfer.finish (Relay z (Knobs.id R) a a) _ q42 q45 :); (Transfer.doneBase q26.stage _ q46 :) :); (Transfer.discharge _ _ (Call z r) _ _ q25 q47 :) :);
        (Transfer.discharge _ _ (Horn z R) _ _ q17 q48 :) :); (Transfer.discharge _ _ q13 _ _ q9 q49 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q50 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q52 :)
      exact Transfer.doneClose _ _ q54); clear r relay_id a; intro P capture r a); exact Production.Relay.refl P a

variable {z} in
set_option maxHeartbeats 4000000 in
lemma Relay.trans {f : z.Via R S} {g : z.Via S T}
    {a : z.Call r} {b : z.Call s} {c : z.Call q}
    (h : z.Relay f a b) (k : z.Relay g b c) :
    z.Relay (g.comp f) a c := by
  (suffices qqq0 : ∀ (P : Production), ∀ (capture : Shape (Production.frame P).g), ∀ (x17 : Shape
     (Production.frame P).g), ∀ {x18 : Voice capture}, ∀ {x19 : Voice x17}, ∀ {x20 : Shape.Hom capture x17}, ∀ {x21 : Frame.Cmd (Production.frame P) x18}, ∀ {x22 : Frame.Cmd (Production.frame P) x19}, (Production.Relay P x20 x21 x22) → ∀ (x24 : Shape
     (Production.frame P).g), ∀ {x25 : Voice x24}, ∀ {x26 : Shape.Hom x17 x24}, ∀ {x27 : Frame.Cmd (Production.frame P) x25}, (Production.Relay P x26 x22 x27) → @Production.Relay P capture x24 x18 x25 (@LinearMap.comp (Grid.𝕜
     (Production.frame P).g) (Grid.𝕜 (Production.frame P).g) (Grid.𝕜 (Production.frame P).g) capture.Sig x17.Sig x24.Sig _ _ _ _ _ _ capture.mod x17.mod x24.mod (RingHom.id (Grid.𝕜 (Production.frame P).g)) (RingHom.id (Grid.𝕜
     (Production.frame P).g)) (RingHom.id (Grid.𝕜 (Production.frame P).g)) (Input.knobs._proof_2 ⟨⟨⟨⟨⟨⟨PUnit.unit, Production.frame P⟩, capture⟩, x17⟩, x24⟩, x26⟩, x20⟩) x26 x20) x21 x27 from (by
      set_option backward.isDefEq.respectTransparency false in
      let qq4 := fixed Production
      let qq7 := (Playhouse.showing z.toPlayhouse z.v).p
      let qq10 := fixed Frame
      let qq16 := Input.shapes (feed z)
      have qq174 := fun (qq1 : ShelfModel.Stage) => have qq172 := (fun (qq2 : ShelfModel.Sample → Production) (qq3 : Rep qq1 z.p qq2) => have qq170 := (fun (qq5 : Reidx qq1) (qq6 : ∀ (i : ShelfModel.Sample), qq2 (qq5.run i) = qq2
        (qq5.run i)) => have qq8 := (Transfer.Prog.models_push _ (fun ρ => Production) qq4 _ qq7 _ (fun i => qq2 (qq5.run i)) (@Transfer.Prog.models_empty qq5.stage) (Rep.reidx qq3 qq5) :); have qq9 := (Transfer.Prog.rep_read _ _ _ _ _
        (frameOf._proof_1 qq7) _ qq8 :); have qq11 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq10 _ ((feed z).f) _ (fun i => Production.frame (qq2 (qq5.run i))) (@Transfer.Prog.models_empty qq5.stage) qq9 :);
        have qq12 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ qq11 :); have qq169 := (fun (qq13 : Reidx qq5.stage) (qq14 : (i : ShelfModel.Sample) → Shape (Production.frame (qq2 (qq5.run (qq13.run i)))).g)
        (qq15 : Rep qq13.stage R.val qq14) => have qq17 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq10 _ ((feed z).f) _ (fun i => Production.frame (qq2 (qq5.run (qq13.run i)))) (@Transfer.Prog.models_empty qq13.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ qq10 (frameOf._proof_1 qq7) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ qq7 _ _ (@Transfer.Prog.models_empty qq13.stage) (@Rep.reidx _ qq4 _ _ _ (Rep.reidx qq3 qq5) qq13))) :);
        have qq18 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ qq17 :); have qq168 := (fun (qq19 : Reidx qq13.stage) (qq20 : (i : ShelfModel.Sample) → Shape (Production.frame (qq2 (qq5.run (qq13.run (qq19.run i))))).g)
        (qq21 : Rep qq19.stage S.val qq20) => have qq22 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq5) qq13) qq19 :); have qq23 := (Transfer.Prog.models_push _ (fun ρ => Production) qq4 _ qq7 _ (fun i => qq2 (qq5.run (qq13.run (qq19.run i))))
        (@Transfer.Prog.models_empty qq19.stage) qq22 :); have qq24 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 qq7) _ qq23 :); have qq25 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq10 _ ((feed z).f) _ (fun i =>
        Production.frame (qq2 (qq5.run (qq13.run (qq19.run i))))) (@Transfer.Prog.models_empty qq19.stage) qq24 :); have qq26 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) qq16 _ R.val _ (fun i => qq14 (qq19.run i)) qq25
        (@Rep.reidx _ qq16 _ R.val qq14 qq15 qq19) :); have qq27 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ qq26 :); have qq167 := (fun (qq28 : Reidx qq19.stage) (qq29 : (i : ShelfModel.Sample) → Voice (qq14 (qq19.run
        (qq28.run i)))) (qq30 : Rep qq28.stage r qq29) => have qq31 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq10 _ ((feed z).f) _ (fun i => Production.frame (qq2 (qq5.run (qq13.run (qq19.run (qq28.run i))))))
        (@Transfer.Prog.models_empty qq28.stage) (@Transfer.Prog.rep_read _ _ _ _ _ qq10 (frameOf._proof_1 qq7) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ qq7 _ _ (@Transfer.Prog.models_empty qq28.stage)
        (@Rep.reidx _ qq4 _ _ _ qq22 qq28))) :); have qq32 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) qq16 _ S.val _ (fun i => qq20 (qq28.run i)) qq31 (@Rep.reidx _ qq16 _ S.val qq20 qq21 qq28) :);
        have qq33 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ qq32 :); have qq166 := (fun (qq34 : Reidx qq28.stage) (qq35 : (i : ShelfModel.Sample) → Voice (qq20 (qq28.run (qq34.run i)))) (qq36 : Rep qq34.stage s qq35) =>
        have qq37 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 qq7) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ qq7 _ _ (@Transfer.Prog.models_empty qq34.stage) (@Rep.reidx _ qq4 _ _ _
        (@Rep.reidx _ qq4 _ _ _ qq22 qq28) qq34)) :); have qq38 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq10 _ ((feed z).f) _ (fun i => Production.frame (qq2 (qq5.run (qq13.run (qq19.run (qq28.run (qq34.run i)))))))
        (@Transfer.Prog.models_empty qq34.stage) qq37 :); have qq39 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) qq16 _ R.val _ (fun i => qq14 (qq19.run (qq28.run (qq34.run i)))) qq38 (@Rep.reidx _ qq16 _ R.val _
        (@Rep.reidx _ qq16 _ R.val _ (@Rep.reidx _ qq16 _ R.val qq14 qq15 qq19) qq28) qq34) :); have qq40 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) qq16 _ S.val _ (fun i => qq20 (qq28.run (qq34.run i))) qq39
        (@Rep.reidx _ qq16 _ S.val _ (@Rep.reidx _ qq16 _ S.val qq20 qq21 qq28) qq34) :); have qq41 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ qq40 :); have qq164 := (fun (qq42 : Reidx qq34.stage)
        (qq43 : (i : ShelfModel.Sample) → Shape.Hom (qq14 (qq19.run (qq28.run (qq34.run (qq42.run i))))) (qq20 (qq28.run (qq34.run (qq42.run i))))) (qq44 : Rep qq42.stage f qq43) => have qq45 := (Transfer.Prog.models_push _ (fun ρ =>
        Production) qq4 _ qq7 _ (fun i => qq2 (qq5.run (qq13.run (qq19.run (qq28.run (qq34.run (qq42.run i))))))) (@Transfer.Prog.models_empty qq42.stage) (@Rep.reidx _ qq4 _ _ _ (@Rep.reidx _ qq4 _ _ _
        (@Rep.reidx _ qq4 _ _ _ qq22 qq28) qq34) qq42) :); have qq46 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 qq7) _ qq45 :); have qq47 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq10 _ ((feed z).f) _ (fun i =>
        Production.frame (qq2 (qq5.run (qq13.run (qq19.run (qq28.run (qq34.run (qq42.run i)))))))) (@Transfer.Prog.models_empty qq42.stage) qq46 :); have qq48 := (Rep.reidx (@Rep.reidx _ qq16 _ R.val _ (@Rep.reidx _ qq16 _ R.val _
        (@Rep.reidx _ qq16 _ R.val qq14 qq15 qq19) qq28) qq34) qq42 :); have qq49 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) qq16 _ R.val _ (fun i => qq14 (qq19.run (qq28.run (qq34.run (qq42.run i))))) qq47 qq48 :);
        have qq50 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Input.Voices (feed z) R) _ r _ (fun i => qq29 (qq34.run (qq42.run i))) qq49 (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r qq29 qq30 qq34) qq42) :);
        have qq51 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ qq50 :); have qq163 := (fun (qq52 : Reidx qq42.stage) (qq53 : (i : ShelfModel.Sample) → Frame.Cmd (Production.frame (qq2 (qq5.run (qq13.run (qq19.run
        (qq28.run (qq34.run (qq42.run (qq52.run i))))))))) (qq29 (qq34.run (qq42.run (qq52.run i))))) (qq54 : Rep qq52.stage a qq53) => have qq55 := (Rep.reidx (@Rep.reidx _ qq4 _ _ _ (@Rep.reidx _ qq4 _ _ _
        (@Rep.reidx _ qq4 _ _ _ qq22 qq28) qq34) qq42) qq52 :); have qq56 := (Transfer.Prog.models_push _ (fun ρ => Production) qq4 _ qq7 _ (fun i => qq2 (qq5.run (qq13.run (qq19.run (qq28.run (qq34.run (qq42.run (qq52.run i))))))))
        (@Transfer.Prog.models_empty qq52.stage) qq55 :); have qq57 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 qq7) _ qq56 :); have qq58 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq10 _ ((feed z).f) _ (fun i =>
        Production.frame (qq2 (qq5.run (qq13.run (qq19.run (qq28.run (qq34.run (qq42.run (qq52.run i))))))))) (@Transfer.Prog.models_empty qq52.stage) qq57 :); have qq59 := (Rep.reidx (@Rep.reidx _ qq16 _ S.val _
        (@Rep.reidx _ qq16 _ S.val _ (@Rep.reidx _ qq16 _ S.val qq20 qq21 qq28) qq34) qq42) qq52 :); have qq60 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) qq16 _ S.val _ (fun i => qq20 (qq28.run (qq34.run (qq42.run
        (qq52.run i))))) qq58 qq59 :); have qq61 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Input.Voices (feed z) S) _ s _ (fun i => qq35 (qq42.run (qq52.run i))) qq60 (@Rep.reidx _ _ _ s _
        (@Rep.reidx _ _ _ s qq35 qq36 qq42) qq52) :); have qq62 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ qq61 :); have qq162 := (fun (qq63 : Reidx qq52.stage) (qq64 : (i : ShelfModel.Sample) → Frame.Cmd
        (Production.frame (qq2 (qq5.run (qq13.run (qq19.run (qq28.run (qq34.run (qq42.run (qq52.run (qq63.run i)))))))))) (qq35 (qq42.run (qq52.run (qq63.run i))))) (qq65 : Rep qq63.stage b qq64) => have qq66 := (Transfer.Prog.models_push _
        (fun ρ => Production) qq4 _ z.p _ (fun i => qq2 (qq5.run (qq13.run (qq19.run (qq28.run (qq34.run (qq42.run (qq52.run (qq63.run i))))))))) (@Transfer.Prog.models_empty qq63.stage) (@Rep.reidx _ qq4 _ _ _ qq55 qq63) :);
        have qq67 := (Rep.reidx (@Rep.reidx _ qq16 _ R.val _ qq48 qq52) qq63 :); have qq68 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) qq16 _ R.val _ (fun i => qq14 (qq19.run (qq28.run (qq34.run (qq42.run
        (qq52.run (qq63.run i))))))) qq66 qq67 :); have qq69 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.2).g) qq16 _ S.val _ (fun i => qq20 (qq28.run (qq34.run (qq42.run (qq52.run (qq63.run i)))))) qq68
        (Rep.reidx qq59 qq63) :); have qq70 := (Rep.reidx (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r qq29 qq30 qq34) qq42) qq52) qq63 :); have qq71 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Horn z R) _ r _
        (fun i => qq29 (qq34.run (qq42.run (qq52.run (qq63.run i))))) qq69 qq70 :); have qq72 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Horn z S) _ s _ (fun i => qq35 (qq42.run (qq52.run (qq63.run i)))) qq71
        (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s qq35 qq36 qq42) qq52) qq63) :); have qq73 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map (feed z) R S) _ f _ (fun i => qq43 (qq52.run
        (qq63.run i))) qq72 (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f qq43 qq44 qq52) qq63) :); have qq74 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd (Production.frame ρ.1.1.1.1.1.2) ρ.1.1.2) (Call z r) _ a _ (fun i => qq53
        (qq63.run i)) qq73 (@Rep.reidx _ _ _ a qq53 qq54 qq63) :); have qq75 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd (Production.frame ρ.1.1.1.1.1.1.2) ρ.1.1.2) (Call z s) _ b _ qq64 qq74 qq65 :);
        have qq76 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Relay ρ.1.1.1.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ qq75 :); have qq161 := (fun (qq77 : Reidx qq63.stage) (qq78 : ∀ (i : ShelfModel.Sample), Production.Relay (qq2 (qq5.run
        (qq13.run (qq19.run (qq28.run (qq34.run (qq42.run (qq52.run (qq63.run (qq77.run i)))))))))) (qq43 (qq52.run (qq63.run (qq77.run i)))) (qq53 (qq63.run (qq77.run i))) (qq64 (qq77.run i))) =>
        have qq79 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 qq7) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ qq7 _ _ (@Transfer.Prog.models_empty qq77.stage) (@Rep.reidx _ qq4 _ _ _
        (@Rep.reidx _ qq4 _ _ _ qq55 qq63) qq77)) :); have qq80 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq10 _ ((feed z).f) _ (fun i => Production.frame (qq2 (qq5.run (qq13.run (qq19.run (qq28.run (qq34.run (qq42.run (qq52.run
        (qq63.run (qq77.run i))))))))))) (@Transfer.Prog.models_empty qq77.stage) qq79 :); have qq81 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ qq80 :); have qq114 := (Rep.reidx (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _
        (@Rep.reidx _ _ _ s qq35 qq36 qq42) qq52) qq63) qq77 :); have qq160 := (fun (qq82 : Reidx qq77.stage) (qq83 : (i : ShelfModel.Sample) → Shape (Production.frame (qq2 (qq5.run (qq13.run (qq19.run (qq28.run (qq34.run (qq42.run
        (qq52.run (qq63.run (qq77.run (qq82.run i)))))))))))).g) (qq84 : Rep qq82.stage T.val qq83) => have qq85 := (Transfer.Prog.models_push _ (fun ρ => Production) qq4 _ qq7 _ (fun i => qq2 (qq5.run (qq13.run (qq19.run (qq28.run
        (qq34.run (qq42.run (qq52.run (qq63.run (qq77.run (qq82.run i))))))))))) (@Transfer.Prog.models_empty qq82.stage) (@Rep.reidx _ qq4 _ _ _ (@Rep.reidx _ qq4 _ _ _ (@Rep.reidx _ qq4 _ _ _ qq55 qq63) qq77) qq82) :);
        have qq86 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 qq7) _ qq85 :); have qq87 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq10 _ ((feed z).f) _ (fun i => Production.frame (qq2 (qq5.run (qq13.run (qq19.run (qq28.run
        (qq34.run (qq42.run (qq52.run (qq63.run (qq77.run (qq82.run i)))))))))))) (@Transfer.Prog.models_empty qq82.stage) qq86 :); have qq88 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) qq16 _ T.val _ qq83 qq87 qq84 :);
        have qq89 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ qq88 :); have qq140 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f qq43 qq44 qq52) qq63) qq77) qq82 :); have qq159 := (fun
        (qq90 : Reidx qq82.stage) (qq91 : (i : ShelfModel.Sample) → Voice (qq83 (qq90.run i))) (qq92 : Rep qq90.stage q qq91) => have qq93 := (Rep.reidx (@Rep.reidx _ qq4 _ _ _ (@Rep.reidx _ qq4 _ _ _
        (@Rep.reidx _ qq4 _ _ _ qq55 qq63) qq77) qq82) qq90 :); have qq94 := (Transfer.Prog.models_push _ (fun ρ => Production) qq4 _ qq7 _ (fun i => qq2 (qq5.run (qq13.run (qq19.run (qq28.run (qq34.run (qq42.run (qq52.run (qq63.run
        (qq77.run (qq82.run (qq90.run i)))))))))))) (@Transfer.Prog.models_empty qq90.stage) qq93 :); have qq95 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 qq7) _ qq94 :); have qq96 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) qq10 _ ((feed z).f) _ (fun i => Production.frame (qq2 (qq5.run (qq13.run (qq19.run (qq28.run (qq34.run (qq42.run (qq52.run (qq63.run (qq77.run (qq82.run (qq90.run i)))))))))))))
        (@Transfer.Prog.models_empty qq90.stage) qq95 :); have qq97 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) qq16 _ S.val _ (fun i => qq20 (qq28.run (qq34.run (qq42.run (qq52.run (qq63.run (qq77.run (qq82.run
        (qq90.run i))))))))) qq96 (@Rep.reidx _ qq16 _ S.val _ (@Rep.reidx _ qq16 _ S.val _ (@Rep.reidx _ qq16 _ S.val _ (Rep.reidx qq59 qq63) qq77) qq82) qq90) :); have qq98 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.2.g) qq16 _ T.val _ (fun i => qq83 (qq90.run i)) qq97 (@Rep.reidx _ qq16 _ T.val qq83 qq84 qq90) :); have qq99 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ qq98 :); have qq145 := (Rep.reidx
        (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a qq53 qq54 qq63) qq77) qq82) qq90 :); have qq157 := (fun (qq100 : Reidx qq90.stage) (qq101 : (i : ShelfModel.Sample) → Shape.Hom (qq20 (qq28.run (qq34.run (qq42.run
        (qq52.run (qq63.run (qq77.run (qq82.run (qq90.run (qq100.run i)))))))))) (qq83 (qq90.run (qq100.run i)))) (qq102 : Rep qq100.stage g qq101) => have qq103 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq10 _ ((feed z).f) _
        (fun i => Production.frame (qq2 (qq5.run (qq13.run (qq19.run (qq28.run (qq34.run (qq42.run (qq52.run (qq63.run (qq77.run (qq82.run (qq90.run (qq100.run i)))))))))))))) (@Transfer.Prog.models_empty qq100.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ qq10 (frameOf._proof_1 qq7) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ qq7 _ _ (@Transfer.Prog.models_empty qq100.stage) (@Rep.reidx _ qq4 _ _ _ qq93 qq100))) :);
        have qq104 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) qq16 _ T.val _ (fun i => qq83 (qq90.run (qq100.run i))) qq103 (@Rep.reidx _ qq16 _ T.val _ (@Rep.reidx _ qq16 _ T.val qq83 qq84 qq90) qq100) :);
        have qq105 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Input.Voices (feed z) T) _ q _ (fun i => qq91 (qq100.run i)) qq104 (Rep.reidx qq92 qq100) :); have qq106 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Frame.Cmd ρ.1.1.2 ρ.2) _ _ qq105 :); have qq110 := (Rep.reidx (@Rep.reidx _ qq16 _ S.val _ (@Rep.reidx _ qq16 _ S.val _ (@Rep.reidx _ qq16 _ S.val _ (Rep.reidx qq59 qq63) qq77) qq82) qq90) qq100 :); have qq115 := (Rep.reidx
        (Rep.reidx (Rep.reidx qq114 qq82) qq90) qq100 :); have qq119 := (Rep.reidx (@Rep.reidx _ _ _ b _ (@Rep.reidx _ _ _ b _ (@Rep.reidx _ _ _ b qq64 qq65 qq77) qq82) qq90) qq100 :); have qq126 := (Rep.reidx (@Rep.reidx _ qq16 _ R.val _
        (@Rep.reidx _ qq16 _ R.val _ (@Rep.reidx _ qq16 _ R.val _ qq67 qq77) qq82) qq90) qq100 :); have qq130 := (Rep.reidx (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _ qq70 qq77) qq82) qq90) qq100 :);
        have qq155 := (fun (qq107 : Reidx qq100.stage) (qq108 : (i : ShelfModel.Sample) → Frame.Cmd (Production.frame (qq2 (qq5.run (qq13.run (qq19.run (qq28.run (qq34.run (qq42.run (qq52.run (qq63.run (qq77.run (qq82.run (qq90.run
        (qq100.run (qq107.run i))))))))))))))) (qq91 (qq100.run (qq107.run i)))) (qq109 : Rep qq107.stage c qq108) => have qq111 := (Transfer.Prog.models_push _ (fun ρ => Production) qq4 _ z.p _ (fun i => qq2 (qq5.run (qq13.run (qq19.run
        (qq28.run (qq34.run (qq42.run (qq52.run (qq63.run (qq77.run (qq82.run (qq90.run (qq100.run (qq107.run i)))))))))))))) (@Transfer.Prog.models_empty qq107.stage) (@Rep.reidx _ qq4 _ _ _ (@Rep.reidx _ qq4 _ _ _ qq93 qq100) qq107) :);
        have qq112 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) qq16 _ S.val _ (fun i => qq20 (qq28.run (qq34.run (qq42.run (qq52.run (qq63.run (qq77.run (qq82.run (qq90.run (qq100.run
        (qq107.run i))))))))))) qq111 (Rep.reidx qq110 qq107) :); have qq113 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.2).g) qq16 _ T.val _ (fun i => qq83 (qq90.run (qq100.run (qq107.run i)))) qq112
        (@Rep.reidx _ qq16 _ T.val _ (@Rep.reidx _ qq16 _ T.val _ (@Rep.reidx _ qq16 _ T.val qq83 qq84 qq90) qq100) qq107) :); have qq116 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Horn z S) _ s _ (fun i => qq35 (qq42.run
        (qq52.run (qq63.run (qq77.run (qq82.run (qq90.run (qq100.run (qq107.run i))))))))) qq113 (Rep.reidx qq115 qq107) :); have qq117 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Horn z T) _ q _ (fun i => qq91 (qq100.run
        (qq107.run i))) qq116 (Rep.reidx (Rep.reidx qq92 qq100) qq107) :); have qq118 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map (feed z) S T) _ g _ (fun i => qq101 (qq107.run i)) qq117
        (@Rep.reidx _ _ _ g qq101 qq102 qq107) :); have qq120 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd (Production.frame ρ.1.1.1.1.1.2) ρ.1.1.2) (Call z s) _ b _ (fun i => qq64 (qq77.run (qq82.run (qq90.run (qq100.run
        (qq107.run i)))))) qq118 (Rep.reidx qq119 qq107) :); have qq121 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd (Production.frame ρ.1.1.1.1.1.1.2) ρ.1.1.2) (Call z q) _ c _ qq108 qq120 qq109 :);
        have qq122 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Relay ρ.1.1.1.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ qq121 :); have qq141 := (Rep.reidx (Rep.reidx (Rep.reidx qq140 qq90) qq100) qq107 :); have qq154 := (fun
        (qq123 : Reidx qq107.stage) (qq124 : ∀ (i : ShelfModel.Sample), Production.Relay (qq2 (qq5.run (qq13.run (qq19.run (qq28.run (qq34.run (qq42.run (qq52.run (qq63.run (qq77.run (qq82.run (qq90.run (qq100.run (qq107.run
        (qq123.run i))))))))))))))) (qq101 (qq107.run (qq123.run i))) (qq64 (qq77.run (qq82.run (qq90.run (qq100.run (qq107.run (qq123.run i))))))) (qq108 (qq123.run i))) => have qq125 := (Transfer.Prog.models_push _ (fun ρ =>
        Production) qq4 _ z.p _ (fun i => qq2 (qq5.run (qq13.run (qq19.run (qq28.run (qq34.run (qq42.run (qq52.run (qq63.run (qq77.run (qq82.run (qq90.run (qq100.run (qq107.run (qq123.run i)))))))))))))))
        (@Transfer.Prog.models_empty qq123.stage) (@Rep.reidx _ qq4 _ _ _ (@Rep.reidx _ qq4 _ _ _ (@Rep.reidx _ qq4 _ _ _ qq93 qq100) qq107) qq123) :); have qq127 := (Transfer.Prog.models_push _ (fun ρ => Shape
        (Production.frame ρ.2).g) qq16 _ R.val _ (fun i => qq14 (qq19.run (qq28.run (qq34.run (qq42.run (qq52.run (qq63.run (qq77.run (qq82.run (qq90.run (qq100.run (qq107.run (qq123.run i))))))))))))) qq125 (Rep.reidx
        (Rep.reidx qq126 qq107) qq123) :); have qq128 := (Rep.reidx (@Rep.reidx _ qq16 _ T.val _ (@Rep.reidx _ qq16 _ T.val _ (@Rep.reidx _ qq16 _ T.val qq83 qq84 qq90) qq100) qq107) qq123 :); have qq129 := (Transfer.Prog.models_push _
        (fun ρ => Shape (Production.frame ρ.1.2).g) qq16 _ T.val _ (fun i => qq83 (qq90.run (qq100.run (qq107.run (qq123.run i))))) qq127 qq128 :); have qq131 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Horn z R) _ r _ (fun i =>
        qq29 (qq34.run (qq42.run (qq52.run (qq63.run (qq77.run (qq82.run (qq90.run (qq100.run (qq107.run (qq123.run i))))))))))) qq129 (Rep.reidx (Rep.reidx qq130 qq107) qq123) :); have qq132 := (Transfer.Prog.models_push _ (fun ρ =>
        Voice ρ.1.2) (Horn z T) _ q _ (fun i => qq91 (qq100.run (qq107.run (qq123.run i)))) qq131 (@Rep.reidx _ _ _ q _ (Rep.reidx (Rep.reidx qq92 qq100) qq107) qq123) :); have qq133 := (Transfer.Prog.models_push _ (fun ρ =>
        Production) qq4 _ qq7 _ (fun i => qq2 (qq5.run (qq13.run (qq19.run (qq28.run (qq34.run (qq42.run (qq52.run (qq63.run (qq77.run (qq82.run (qq90.run (qq100.run (qq107.run (qq123.run i)))))))))))))))
        (@Transfer.Prog.models_empty qq123.stage) (@Rep.reidx _ qq4 _ _ _ (@Rep.reidx _ qq4 _ _ _ (@Rep.reidx _ qq4 _ _ _ qq93 qq100) qq107) qq123) :); have qq134 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 qq7) _ qq133 :);
        have qq135 := (Transfer.Prog.models_push _ (fun ρ => Frame) qq10 _ ((feed z).f) _ (fun i => Production.frame (qq2 (qq5.run (qq13.run (qq19.run (qq28.run (qq34.run (qq42.run (qq52.run (qq63.run (qq77.run (qq82.run (qq90.run
        (qq100.run (qq107.run (qq123.run i)))))))))))))))) (@Transfer.Prog.models_empty qq123.stage) qq134 :); have qq136 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) qq16 _ R.val _ (fun i => qq14 (qq19.run (qq28.run (qq34.run
        (qq42.run (qq52.run (qq63.run (qq77.run (qq82.run (qq90.run (qq100.run (qq107.run (qq123.run i))))))))))))) qq135 (Rep.reidx (Rep.reidx qq126 qq107) qq123) :); have qq137 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.2.g) qq16 _ S.val _ (fun i => qq20 (qq28.run (qq34.run (qq42.run (qq52.run (qq63.run (qq77.run (qq82.run (qq90.run (qq100.run (qq107.run (qq123.run i)))))))))))) qq136 (@Rep.reidx _ qq16 _ S.val _
        (Rep.reidx qq110 qq107) qq123) :); have qq138 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) qq16 _ T.val _ (fun i => qq83 (qq90.run (qq100.run (qq107.run (qq123.run i))))) qq137 qq128 :);
        have qq139 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map (feed z) S T) _ g _ (fun i => qq101 (qq107.run (qq123.run i))) qq138 (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g qq101 qq102 qq107) qq123) :);
        have qq142 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map (feed z) R S) _ f _ (fun i => qq43 (qq52.run (qq63.run (qq77.run (qq82.run (qq90.run (qq100.run (qq107.run (qq123.run i))))))))) qq139
        (Rep.reidx qq141 qq123) :); have qq143 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.knobs._proof_3 (feed z) R S T g f) _ qq142 :); have qq144 := (@Transfer.Prog.models_push qq123.stage
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) × Voice ρ.1.2) × Voice ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map (feed z) R T)
        (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) × Voice ρ.1.2) (fun ρ => Voice ρ.1.2) (Horn z T) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) (fun ρ => Voice ρ.1.2) (Horn z R) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) (fun ρ => Shape (Production.frame ρ.1.2).g) qq16 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) qq16 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Production) qq4 Transfer.Prog.empty z.p) R.val) T.val) r) q) (Knobs.Arr.comp g f) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, qq2 (qq5.run (qq13.run (qq19.run (qq28.run (qq34.run (qq42.run (qq52.run (qq63.run (qq77.run (qq82.run (qq90.run (qq100.run
        (qq107.run (qq123.run i))))))))))))))⟩, qq14 (qq19.run (qq28.run (qq34.run (qq42.run (qq52.run (qq63.run (qq77.run (qq82.run (qq90.run (qq100.run (qq107.run (qq123.run i))))))))))))⟩, qq83 (qq90.run (qq100.run (qq107.run
        (qq123.run i))))⟩, qq29 (qq34.run (qq42.run (qq52.run (qq63.run (qq77.run (qq82.run (qq90.run (qq100.run (qq107.run (qq123.run i))))))))))⟩, qq91 (qq100.run (qq107.run (qq123.run i)))⟩) (fun i => qq101 (qq107.run
        (qq123.run i)) ∘ₗ qq43 (qq52.run (qq63.run (qq77.run (qq82.run (qq90.run (qq100.run (qq107.run (qq123.run i))))))))) qq132 qq143 :); have qq146 := (Rep.reidx (Rep.reidx (Rep.reidx qq145 qq100) qq107) qq123 :);
        have qq147 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd (Production.frame ρ.1.1.1.1.1.2) ρ.1.1.2) (Call z r) _ a _ (fun i => qq53 (qq63.run (qq77.run (qq82.run (qq90.run (qq100.run (qq107.run
        (qq123.run i)))))))) qq144 qq146 :); have qq148 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd (Production.frame ρ.1.1.1.1.1.1.2) ρ.1.1.2) (Call z q) _ c _ (fun i => qq108 (qq123.run i)) qq147
        (@Rep.reidx _ _ _ c qq108 qq109 qq123) :); have qq149 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Relay ρ.1.1.1.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ qq148 :); have qq152 := (fun (qq150 : ShelfModel.Sample) =>
        have qq151 := (qq78 (qq82.run (qq90.run (qq100.run (qq107.run (qq123.run qq150))))) :); (qqq0 _ _ _ qq151 _ (qq124 qq150) :) :); have qq153 := (Transfer.finish (Relay z (Knobs.Arr.comp g f) a c) _ qq149 qq152 :);
        (Transfer.doneBase qq123.stage _ qq153 :) :); (Transfer.dischargeProof _ _ _ k _ qq122 qq154 :) :); (Transfer.discharge _ _ (Call z q) _ _ qq106 qq155 :) :); (Transfer.discharge _ _ (Input.Map (feed z) S T) _ _ qq99 qq157 :) :);
        (Transfer.discharge _ _ (Horn z T) _ _ qq89 qq159 :) :); (Transfer.discharge _ _ qq16 _ _ qq81 qq160 :) :); (Transfer.dischargeProof _ _ _ h _ qq76 qq161 :) :); (Transfer.discharge _ _ (Call z s) _ _ qq62 qq162 :) :);
        (Transfer.discharge _ _ (Call z r) _ _ qq51 qq163 :) :); (Transfer.discharge _ _ (Input.Map (feed z) R S) _ _ qq41 qq164 :) :); (Transfer.discharge _ _ (Horn z S) _ _ qq33 qq166 :) :); (Transfer.discharge _ _
        (Horn z R) _ _ qq27 qq167 :) :); (Transfer.discharge _ _ qq16 _ _ qq18 qq168 :) :); (Transfer.discharge _ _ qq16 _ _ qq12 qq169 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ qq3 qq3) qq170 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Production) qq172 :)
      exact Transfer.doneClose _ _ qq174); clear r s q trans f g a b c h k; intro P capture capture r s f a b h capture q g c k); exact h.trans k

set_option maxHeartbeats 4000000 in
lemma relay_fst (a : z.Call r) (s : z.Horn S) :
    z.Relay (Knobs.fst (K := z.feed.knobs) ..) (z.feed.stereo a (0 : z.Call s)) a := by
  (suffices q0 : ∀ (P : Production), ∀ (capture : Shape (Production.frame P).g), ∀ (x9 : Shape (Production.frame P).g), ∀ {x10 : Voice capture}, ∀ (x11 : Voice x9), ∀ (x12 : Frame.Cmd (Production.frame P) x10), @Production.Relay P
     (Shape.prod capture x9) capture (Voice.prod x10 x11) x10 (LinearMap.fst (Grid.𝕜 (Production.frame P).g) capture.Sig x9.Sig) (Frame.stereo (Production.frame P) x12 0) x12 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := (Playhouse.showing z.toPlayhouse z.v).p
      let q9 := fixed Frame
      let q15 := Input.shapes (feed z)
      have q84 := fun (q1 : ShelfModel.Stage) => have q82 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q80 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q6 _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
        (frameOf._proof_1 q6) _ q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q8 :);
        have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q10 :); have q79 := (fun (q12 : Reidx q4.stage) (q13 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q4.run (q12.run i)))).g)
        (q14 : Rep q12.stage R.val q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q9 (frameOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q6 _ _ (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q4) q12))) :);
        have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q16 :); have q78 := (fun (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q4.run (q12.run (q18.run i))))).g)
        (q20 : Rep q18.stage S.val q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q6 _ (fun i => q2 (q4.run (q12.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q12) q18) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q6) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run
        (q12.run (q18.run i))))) (@Transfer.Prog.models_empty q18.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q15 _ R.val _ (fun i => q13 (q18.run i)) q23 (@Rep.reidx _ q15 _ R.val q13 q14 q18) :);
        have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q24 :); have q77 := (fun (q26 : Reidx q18.stage) (q27 : (i : ShelfModel.Sample) → Voice (q13 (q18.run (q26.run i)))) (q28 : Rep q26.stage r q27) =>
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run (q12.run (q18.run (q26.run i)))))) (@Transfer.Prog.models_empty q26.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q9
        (frameOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q6 _ _ (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q18) q26))) :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q15 _ S.val _ (fun i => q19 (q26.run i)) q29 (@Rep.reidx _ q15 _ S.val q19 q20 q26) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q30 :);
        have q76 := (fun (q32 : Reidx q26.stage) (q33 : (i : ShelfModel.Sample) → Voice (q19 (q26.run (q32.run i)))) (q34 : Rep q32.stage s q33) => have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q6) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q6 _ _ (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q18) q26) q32)) :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run (q12.run (q18.run (q26.run (q32.run i))))))) (@Transfer.Prog.models_empty q32.stage) q35 :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q15 _ R.val _ (fun i => q13 (q18.run (q26.run (q32.run i)))) q36 (@Rep.reidx _ q15 _ R.val _ (@Rep.reidx _ q15 _ R.val _
        (@Rep.reidx _ q15 _ R.val q13 q14 q18) q26) q32) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Input.Voices (feed z) R) _ r _ (fun i => q27 (q32.run i)) q37 (Rep.reidx q28 q32) :);
        have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q38 :); have q75 := (fun (q40 : Reidx q32.stage) (q41 : (i : ShelfModel.Sample) → Frame.Cmd (Production.frame (q2 (q4.run (q12.run (q18.run (q26.run
        (q32.run (q40.run i)))))))) (q27 (q32.run (q40.run i)))) (q42 : Rep q40.stage a q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q12.run (q18.run (q26.run
        (q32.run (q40.run i))))))) (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q18) q26) q32) q40) :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q6 _ (fun i => q2 (q4.run (q12.run (q18.run (q26.run (q32.run (q40.run i))))))) (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q18) q26) q32) q40) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q6) _ q44 :); have q46 := (Transfer.Prog.models_push _
        (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run (q12.run (q18.run (q26.run (q32.run (q40.run i)))))))) (@Transfer.Prog.models_empty q40.stage) q45 :); have q47 := (Rep.reidx (@Rep.reidx _ q15 _ R.val _
        (@Rep.reidx _ q15 _ R.val _ (@Rep.reidx _ q15 _ R.val q13 q14 q18) q26) q32) q40 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q15 _ R.val _ (fun i => q13 (q18.run (q26.run (q32.run (q40.run i))))) q46 q47 :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q15 _ S.val _ (fun i => q19 (q26.run (q32.run (q40.run i)))) q48 (@Rep.reidx _ q15 _ S.val _ (@Rep.reidx _ q15 _ S.val _
        (@Rep.reidx _ q15 _ S.val q19 q20 q26) q32) q40) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 (feed z) R.val S.val) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Shape
        (Production.frame ρ.2).g) q15 _ ((Knobs.prod R S).val) _ (fun i => Shape.prod (q13 (q18.run (q26.run (q32.run (q40.run i))))) (q19 (q26.run (q32.run (q40.run i))))) q43 q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape (Production.frame ρ.1.2).g) q15 _ R.val _ (fun i => q13 (q18.run (q26.run (q32.run (q40.run i))))) q51 q47 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q15 _ R.val _ (fun i => q13 (q18.run (q26.run
        (q32.run (q40.run i))))) q46 q47 :); have q54 := (Rep.reidx (@Rep.reidx _ q15 _ S.val _ (@Rep.reidx _ q15 _ S.val q19 q20 q26) q32) q40 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q15 _ S.val _ (fun i =>
        q19 (q26.run (q32.run (q40.run i)))) q53 q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Input.Voices (feed z) R) _ r _ (fun i => q27 (q32.run (q40.run i))) q55 (@Rep.reidx _ _ _ r _
        (Rep.reidx q28 q32) q40) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Input.Voices (feed z) S) _ s _ (fun i => q33 (q40.run i)) q56 (Rep.reidx q34 q40) :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Input.prodVoice._proof_2 (feed z) R S r s) _ q57 :); have q59 := (@Transfer.Prog.models_push q40.stage ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) (fun ρ =>
        Voice ρ.1.2) (Horn z (Knobs.prod R S)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Shape (Production.frame ρ.1.2).g) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Production)
        (fun ρ => Shape (Production.frame ρ.2).g) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (Knobs.prod R S).val) R.val) (Input.prodVoice (feed z) r s) (fun i => ⟨⟨⟨PUnit.unit, q2
        (q4.run (q12.run (q18.run (q26.run (q32.run (q40.run i))))))⟩, Shape.prod (q13 (q18.run (q26.run (q32.run (q40.run i))))) (q19 (q26.run (q32.run (q40.run i))))⟩, q13 (q18.run (q26.run (q32.run (q40.run i))))⟩) (fun i => Voice.prod
        (q27 (q32.run (q40.run i))) (q33 (q40.run i))) q52 q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Horn z R) _ r _ (fun i => q27 (q32.run (q40.run i))) q59 (@Rep.reidx _ _ _ r _ (Rep.reidx q28 q32) q40) :);
        have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_6 (feed z) R S) _ q55 :); have q62 := (@Transfer.Prog.models_push q40.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) × Voice ρ.1.2) × Voice ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map (feed z) (Knobs.prod R S) R) (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) × Voice ρ.1.2) (fun ρ => Voice ρ.1.2) (Horn z R) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) (fun ρ => Voice ρ.1.2) (Horn z (Knobs.prod R S)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) (fun ρ => Shape (Production.frame ρ.1.2).g) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Production)
        (fixed Production) Transfer.Prog.empty z.p) (Knobs.prod R S).val) R.val) (Input.prodVoice (feed z) r s)) r) (Knobs.fst R S) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q12.run (q18.run (q26.run (q32.run (q40.run i))))))⟩, Shape.prod (q13
        (q18.run (q26.run (q32.run (q40.run i))))) (q19 (q26.run (q32.run (q40.run i))))⟩, q13 (q18.run (q26.run (q32.run (q40.run i))))⟩, Voice.prod (q27 (q32.run (q40.run i))) (q33 (q40.run i))⟩, q27 (q32.run (q40.run i))⟩) (fun i =>
        LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q4.run (q12.run (q18.run (q26.run (q32.run (q40.run i)))))))).g) (q13 (q18.run (q26.run (q32.run (q40.run i))))).Sig (q19 (q26.run (q32.run (q40.run i)))).Sig) q60 q61 :);
        have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.instZeroElCmd._proof_1 (feed z) S s) _ (@Transfer.Prog.models_push _ _ _ _ _ s _ _ (@Transfer.Prog.models_push _ _ _ q15 _ S.val _ _ q46 q54) (Rep.reidx q34 q40)) :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.1.1.2 ρ.1.2) (Input.Cmd (feed z) r) _ a _ q41 q57 q42 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.1.1.1.2 ρ.1.2) (Input.Cmd
        (feed z) s) _ 0 _ (fun i => 0) q64 q63 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.stereo._proof_1 (feed z) R S r s a 0) _ q65 :); have q67 := (@Transfer.Prog.models_push q40.stage
        ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) × Voice ρ.1.2) × Voice ρ.1.2) × Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (fun ρ => Frame.Cmd
        (Production.frame ρ.1.1.1.1.1.2) ρ.1.1.2) (Call z (Input.prodVoice (feed z) r s)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape
        (Production.frame ρ.1.2).g) × Voice ρ.1.2) × Voice ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map (feed z) (Knobs.prod R S) R) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) × Voice ρ.1.2) (fun ρ => Voice ρ.1.2) (Horn z R) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape
        (Production.frame ρ.1.2).g) (fun ρ => Voice ρ.1.2) (Horn z (Knobs.prod R S)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Shape (Production.frame ρ.1.2).g) q15
        (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (Knobs.prod R S).val) R.val)
        (Input.prodVoice (feed z) r s)) r) (Knobs.fst R S)) (Input.stereo (feed z) a 0) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q12.run (q18.run (q26.run (q32.run (q40.run i))))))⟩, Shape.prod (q13 (q18.run (q26.run (q32.run (q40.run i)))))
        (q19 (q26.run (q32.run (q40.run i))))⟩, q13 (q18.run (q26.run (q32.run (q40.run i))))⟩, Voice.prod (q27 (q32.run (q40.run i))) (q33 (q40.run i))⟩, q27 (q32.run (q40.run i))⟩, LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q4.run
        (q12.run (q18.run (q26.run (q32.run (q40.run i)))))))).g) (q13 (q18.run (q26.run (q32.run (q40.run i))))).Sig (q19 (q26.run (q32.run (q40.run i)))).Sig⟩) (fun i => Frame.stereo (Production.frame (q2 (q4.run (q12.run (q18.run
        (q26.run (q32.run (q40.run i)))))))) (q41 i) 0) q62 q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd (Production.frame ρ.1.1.1.1.1.1.2) ρ.1.1.2) (Call z r) _ a _ q41 q67 q42 :);
        have q69 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Relay ρ.1.1.1.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q68 :);
        have q73 : (∀ (q70 : ShelfModel.Sample), @Production.Relay (q2 (q4.run (q12.run (q18.run (q26.run (q32.run (q40.run q70))))))) (Shape.prod (q13 (q18.run (q26.run (q32.run (q40.run q70))))) (q19 (q26.run (q32.run (q40.run q70)))))
          (q13 (q18.run (q26.run (q32.run (q40.run q70))))) (Voice.prod (q27 (q32.run (q40.run q70))) (q33 (q40.run q70))) (q27 (q32.run (q40.run q70))) (LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q4.run (q12.run (q18.run (q26.run
          (q32.run (q40.run q70)))))))).g) (q13 (q18.run (q26.run (q32.run (q40.run q70))))).Sig (q19 (q26.run (q32.run (q40.run q70)))).Sig) (Frame.stereo (Production.frame (q2 (q4.run (q12.run (q18.run (q26.run (q32.run
          (q40.run q70)))))))) (q41 q70) 0) (q41 q70)) := (fun (q70 : ShelfModel.Sample) => let q71 := (q26.run (q32.run (q40.run q70)) :); (@q0 (q2 (q4.run (q12.run (q18.run q71)))) (q13 (q18.run q71)) (q19 q71) (q27 (q32.run
        (q40.run q70))) (q33 (q40.run q70)) (q41 q70) :) :); have q74 := (Transfer.finish (@Relay z (Knobs.prod R S) R (Input.prodVoice (feed z) r s) r (Knobs.fst R S) (Input.stereo (feed z) a 0) a) _ q69 q73 :);
        (Transfer.doneBase q40.stage _ q74 :) :); (Transfer.discharge _ _ (Call z r) _ _ q39 q75 :) :); (Transfer.discharge _ _ (Horn z S) _ _ q31 q76 :) :); (Transfer.discharge _ _ (Horn z R) _ _ q25 q77 :) :);
        (Transfer.discharge _ _ q15 _ _ q17 q78 :) :); (Transfer.discharge _ _ q15 _ _ q11 q79 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q80 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q82 :)
      exact Transfer.doneClose _ _ q84); clear r relay_fst a s; intro P capture capture r s a); exact Production.Relay.fst P a s

set_option maxHeartbeats 4000000 in
lemma relay_snd (r : z.Horn R) (b : z.Call s) :
    z.Relay (Knobs.snd (K := z.feed.knobs) ..) (z.feed.stereo (0 : z.Call r) b) b := by
  (suffices q0 : ∀ (P : Production), ∀ (capture : Shape (Production.frame P).g), ∀ (x9 : Shape (Production.frame P).g), ∀ (x10 : Voice capture), ∀ {x11 : Voice x9}, ∀ (x12 : Frame.Cmd (Production.frame P) x11), @Production.Relay P
     (Shape.prod capture x9) x9 (Voice.prod x10 x11) x11 (LinearMap.snd (Grid.𝕜 (Production.frame P).g) capture.Sig x9.Sig) (Frame.stereo (Production.frame P) 0 x12) x12 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := (Playhouse.showing z.toPlayhouse z.v).p
      let q9 := fixed Frame
      let q15 := Input.shapes (feed z)
      have q84 := fun (q1 : ShelfModel.Stage) => have q82 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q80 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q6 _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
        (frameOf._proof_1 q6) _ q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q8 :);
        have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q10 :); have q79 := (fun (q12 : Reidx q4.stage) (q13 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q4.run (q12.run i)))).g)
        (q14 : Rep q12.stage R.val q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q9 (frameOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q6 _ _ (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q4) q12))) :);
        have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q16 :); have q78 := (fun (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q4.run (q12.run (q18.run i))))).g)
        (q20 : Rep q18.stage S.val q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q6 _ (fun i => q2 (q4.run (q12.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q12) q18) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q6) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run
        (q12.run (q18.run i))))) (@Transfer.Prog.models_empty q18.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q15 _ R.val _ (fun i => q13 (q18.run i)) q23 (@Rep.reidx _ q15 _ R.val q13 q14 q18) :);
        have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q24 :); have q77 := (fun (q26 : Reidx q18.stage) (q27 : (i : ShelfModel.Sample) → Voice (q13 (q18.run (q26.run i)))) (q28 : Rep q26.stage r q27) =>
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run (q12.run (q18.run (q26.run i)))))) (@Transfer.Prog.models_empty q26.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q9
        (frameOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q6 _ _ (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q18) q26))) :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q15 _ S.val _ (fun i => q19 (q26.run i)) q29 (@Rep.reidx _ q15 _ S.val q19 q20 q26) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q30 :);
        have q76 := (fun (q32 : Reidx q26.stage) (q33 : (i : ShelfModel.Sample) → Voice (q19 (q26.run (q32.run i)))) (q34 : Rep q32.stage s q33) => have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q6) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q6 _ _ (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q18) q26) q32)) :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run (q12.run (q18.run (q26.run (q32.run i))))))) (@Transfer.Prog.models_empty q32.stage) q35 :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q15 _ S.val _ (fun i => q19 (q26.run (q32.run i))) q36 (@Rep.reidx _ q15 _ S.val _ (@Rep.reidx _ q15 _ S.val q19 q20 q26) q32) :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Input.Voices (feed z) S) _ s _ q33 q37 q34 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q38 :); have q75 := (fun
        (q40 : Reidx q32.stage) (q41 : (i : ShelfModel.Sample) → Frame.Cmd (Production.frame (q2 (q4.run (q12.run (q18.run (q26.run (q32.run (q40.run i)))))))) (q33 (q40.run i))) (q42 : Rep q40.stage b q41) =>
        have q43 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q12.run (q18.run (q26.run (q32.run (q40.run i))))))) (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q18) q26) q32) q40) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q6 _ (fun i => q2 (q4.run (q12.run
        (q18.run (q26.run (q32.run (q40.run i))))))) (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q18) q26) q32) q40) :);
        have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q6) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run (q12.run (q18.run (q26.run (q32.run
        (q40.run i)))))))) (@Transfer.Prog.models_empty q40.stage) q45 :); have q47 := (Rep.reidx (@Rep.reidx _ q15 _ R.val _ (@Rep.reidx _ q15 _ R.val _ (@Rep.reidx _ q15 _ R.val q13 q14 q18) q26) q32) q40 :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q15 _ R.val _ (fun i => q13 (q18.run (q26.run (q32.run (q40.run i))))) q46 q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q15 _ S.val _
        (fun i => q19 (q26.run (q32.run (q40.run i)))) q48 (@Rep.reidx _ q15 _ S.val _ (@Rep.reidx _ q15 _ S.val _ (@Rep.reidx _ q15 _ S.val q19 q20 q26) q32) q40) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1
        (feed z) R.val S.val) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q15 _ ((Knobs.prod R S).val) _ (fun i => Shape.prod (q13 (q18.run (q26.run (q32.run (q40.run i))))) (q19 (q26.run
        (q32.run (q40.run i))))) q43 q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.2).g) q15 _ S.val _ (fun i => q19 (q26.run (q32.run (q40.run i)))) q51 (@Rep.reidx _ q15 _ S.val _
        (@Rep.reidx _ q15 _ S.val _ (@Rep.reidx _ q15 _ S.val q19 q20 q26) q32) q40) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q15 _ R.val _ (fun i => q13 (q18.run (q26.run (q32.run (q40.run i))))) q46 q47 :);
        have q54 := (Rep.reidx (@Rep.reidx _ q15 _ S.val _ (@Rep.reidx _ q15 _ S.val q19 q20 q26) q32) q40 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q15 _ S.val _ (fun i => q19 (q26.run (q32.run
        (q40.run i)))) q53 q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Input.Voices (feed z) R) _ r _ (fun i => q27 (q32.run (q40.run i))) q55 (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q27 q28 q32) q40) :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Input.Voices (feed z) S) _ s _ (fun i => q33 (q40.run i)) q56 (Rep.reidx q34 q40) :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.prodVoice._proof_2
        (feed z) R S r s) _ q57 :); have q59 := (@Transfer.Prog.models_push q40.stage ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) (fun ρ => Voice ρ.1.2) (Horn z
        (Knobs.prod R S)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Shape (Production.frame ρ.1.2).g) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
        (Production.frame ρ.2).g) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (Knobs.prod R S).val) S.val) (Input.prodVoice (feed z) r s) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q12.run
        (q18.run (q26.run (q32.run (q40.run i))))))⟩, Shape.prod (q13 (q18.run (q26.run (q32.run (q40.run i))))) (q19 (q26.run (q32.run (q40.run i))))⟩, q19 (q26.run (q32.run (q40.run i)))⟩) (fun i => Voice.prod (q27 (q32.run (q40.run i)))
        (q33 (q40.run i))) q52 q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Horn z S) _ s _ (fun i => q33 (q40.run i)) q59 (Rep.reidx q34 q40) :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _
        (Input.knobs._proof_7 (feed z) R S) _ q55 :); have q62 := (@Transfer.Prog.models_push q40.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape
        (Production.frame ρ.1.2).g) × Voice ρ.1.2) × Voice ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map (feed z) (Knobs.prod R S) S) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) × Voice ρ.1.2) (fun ρ => Voice ρ.1.2) (Horn z S) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape
        (Production.frame ρ.1.2).g) (fun ρ => Voice ρ.1.2) (Horn z (Knobs.prod R S)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Shape (Production.frame ρ.1.2).g) q15
        (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (Knobs.prod R S).val) S.val)
        (Input.prodVoice (feed z) r s)) s) (Knobs.snd R S) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q12.run (q18.run (q26.run (q32.run (q40.run i))))))⟩, Shape.prod (q13 (q18.run (q26.run (q32.run (q40.run i))))) (q19 (q26.run (q32.run
        (q40.run i))))⟩, q19 (q26.run (q32.run (q40.run i)))⟩, Voice.prod (q27 (q32.run (q40.run i))) (q33 (q40.run i))⟩, q33 (q40.run i)⟩) (fun i => LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q4.run (q12.run (q18.run (q26.run (q32.run
        (q40.run i)))))))).g) (q13 (q18.run (q26.run (q32.run (q40.run i))))).Sig (q19 (q26.run (q32.run (q40.run i)))).Sig) q60 q61 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.instZeroElCmd._proof_1 (feed z) R r) _
        (@Transfer.Prog.models_push _ _ _ _ _ r _ _ q53 (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q27 q28 q32) q40)) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.1.1.2 ρ.1.2) (Input.Cmd (feed z) r) _ 0 _ (fun i =>
        0) q57 q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.1.1.1.2 ρ.1.2) (Input.Cmd (feed z) s) _ b _ q41 q64 q42 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.stereo._proof_1
        (feed z) R S r s 0 b) _ q65 :); have q67 := (@Transfer.Prog.models_push q40.stage ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape
        (Production.frame ρ.1.2).g) × Voice ρ.1.2) × Voice ρ.1.2) × Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (fun ρ => Frame.Cmd (Production.frame ρ.1.1.1.1.1.2) ρ.1.1.2) (Call z (Input.prodVoice (feed z) r s)) (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) × Voice ρ.1.2) × Voice ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map (feed z) (Knobs.prod R S) S)
        (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) × Voice ρ.1.2) (fun ρ => Voice ρ.1.2) (Horn z S) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) (fun ρ => Voice ρ.1.2) (Horn z (Knobs.prod R S)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) (fun ρ => Shape (Production.frame ρ.1.2).g) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Production)
        (fixed Production) Transfer.Prog.empty z.p) (Knobs.prod R S).val) S.val) (Input.prodVoice (feed z) r s)) s) (Knobs.snd R S)) (Input.stereo (feed z) 0 b) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q12.run (q18.run (q26.run (q32.run
        (q40.run i))))))⟩, Shape.prod (q13 (q18.run (q26.run (q32.run (q40.run i))))) (q19 (q26.run (q32.run (q40.run i))))⟩, q19 (q26.run (q32.run (q40.run i)))⟩, Voice.prod (q27 (q32.run (q40.run i))) (q33 (q40.run i))⟩, q33
        (q40.run i)⟩, LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q4.run (q12.run (q18.run (q26.run (q32.run (q40.run i)))))))).g) (q13 (q18.run (q26.run (q32.run (q40.run i))))).Sig (q19 (q26.run (q32.run (q40.run i)))).Sig⟩) (fun i =>
        Frame.stereo (Production.frame (q2 (q4.run (q12.run (q18.run (q26.run (q32.run (q40.run i)))))))) 0 (q41 i)) q62 q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd (Production.frame ρ.1.1.1.1.1.1.2) ρ.1.1.2)
        (Call z s) _ b _ q41 q67 q42 :); have q69 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Relay ρ.1.1.1.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q68 :);
        have q73 : (∀ (q70 : ShelfModel.Sample), @Production.Relay (q2 (q4.run (q12.run (q18.run (q26.run (q32.run (q40.run q70))))))) (Shape.prod (q13 (q18.run (q26.run (q32.run (q40.run q70))))) (q19 (q26.run (q32.run (q40.run q70)))))
          (q19 (q26.run (q32.run (q40.run q70)))) (Voice.prod (q27 (q32.run (q40.run q70))) (q33 (q40.run q70))) (q33 (q40.run q70)) (LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q4.run (q12.run (q18.run (q26.run (q32.run
          (q40.run q70)))))))).g) (q13 (q18.run (q26.run (q32.run (q40.run q70))))).Sig (q19 (q26.run (q32.run (q40.run q70)))).Sig) (Frame.stereo (Production.frame (q2 (q4.run (q12.run (q18.run (q26.run (q32.run (q40.run q70)))))))) 0
          (q41 q70)) (q41 q70)) := (fun (q70 : ShelfModel.Sample) => let q71 := (q26.run (q32.run (q40.run q70)) :); (@q0 (q2 (q4.run (q12.run (q18.run q71)))) (q13 (q18.run q71)) (q19 q71) (q27 (q32.run (q40.run q70))) (q33 (q40.run q70))
        (q41 q70) :) :); have q74 := (Transfer.finish (@Relay z (Knobs.prod R S) S (Input.prodVoice (feed z) r s) s (Knobs.snd R S) (Input.stereo (feed z) 0 b) b) _ q69 q73 :); (Transfer.doneBase q40.stage _ q74 :) :);
        (Transfer.discharge _ _ (Call z s) _ _ q39 q75 :) :); (Transfer.discharge _ _ (Horn z S) _ _ q31 q76 :) :); (Transfer.discharge _ _ (Horn z R) _ _ q25 q77 :) :); (Transfer.discharge _ _ q15 _ _ q17 q78 :) :);
        (Transfer.discharge _ _ q15 _ _ q11 q79 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q82 :)
      exact Transfer.doneClose _ _ q84); clear s relay_snd r b; intro P capture capture r s b); exact Production.Relay.snd P r b

end

variable {z} {p : HPrime} {o : Obs z.G}

namespace Session
variable (b d : z.Session p o)

def Silent (t : z.Call b.horn) :=
  b.pin ∈ₕ z.mute p b.load t

lemma silent_zero : b.Silent 0 := by
  rw [Silent,mute,z.press.mute_zero _ b.cued.listen]
  exact b.mem

lemma silent_add {t u : z.Call b.horn} (ht : z.Valid t) (hu : z.Valid u) :
    b.Silent (t+u) ↔ b.Silent t ∧ b.Silent u := by
  rw [Silent,z.mute_add p b.cued ht hu,Zone.mem_inf]
  rfl

/-- b accesses d, relaying valid calls. -/
structure Access (f : z.Via b.port d.port) : Prop where
  projects : z.Projects b.load d.load f
  pin : z.H.act f b.pin = d.pin
  listen {t} : z.Valid t → ∃ a, z.Valid a ∧ z.Relay f a t ∧ (b.Silent a ↔ d.Silent t)

lemma access_id : b.Access b (Knobs.id (K := z.feed.knobs) _) :=
  ⟨z.projects_id _,act_id ..,fun ht => ⟨_,ht,z.relay_id _,Iff.rfl⟩⟩

variable {b d} in
lemma Access.trans {e : z.Session p o} {f g}
    (h : b.Access d f) (k : d.Access e g) :
    b.Access e (g.comp f) := by
  refine ⟨h.projects.trans k.projects,by rw [act_comp,h.pin,k.pin],fun ht => ?_⟩
  obtain ⟨_,hu,r,s⟩ := k.listen ht
  obtain ⟨_,hv,r',s'⟩ := h.listen hu
  exact ⟨_,hv,r'.trans r,s'.trans s⟩

instance : Preorder (z.Session p o) where
  le b d := ∃ f, d.Access b f
  le_refl b := ⟨_,b.access_id⟩
  le_trans _ _ _ := by rintro ⟨_,h⟩ ⟨_,k⟩; exact ⟨_,k.trans h⟩

abbrev prod : z.Session p o where
  port := Knobs.prod (K := z.feed.knobs) b.port d.port
  load := z.combine b.load d.load
  horn := z.Both b.horn d.horn
  cued := b.cued.combine d.cued
  pin := b.pin.pair d.pin
  mem := by
    rw [z.flood_combine p b.cued.toFeed d.cued.toFeed]
    simpa using And.intro b.mem d.mem

lemma silent_stereo {t : z.Call b.horn} {u : z.Call d.horn}
    (ht : z.Valid t) (hu : z.Valid u) :
    (b.prod d).Silent (z.feed.stereo t u) ↔ b.Silent t ∧ d.Silent u := by
  simp [Silent,mute,prod,combine,z.press.mute_stereo _ b.cued.listen d.cued.listen ht hu]

open FQ.Input

instance : IsDirectedOrder (z.Session p o) where
  directed b d := by
    refine ⟨b.prod d,⟨_,z.projects_fst ..,by simp [prod],?_⟩,⟨_,z.projects_snd ..,by simp [prod],?_⟩⟩
    · exact fun ht => ⟨_,ht.stereo valid_zero,z.relay_fst ..,
        (silent_stereo b d ht valid_zero).trans (and_iff_left d.silent_zero)⟩
    · exact fun ht => ⟨_,valid_zero.stereo ht,z.relay_snd ..,
        (silent_stereo b d valid_zero ht).trans (and_iff_right b.silent_zero)⟩

open Filter
lemma reaches : ∀ᶠ b in atTop, ∃ f, Session.Access b d f :=
  eventually_ge_atTop d

end Session
end Run

end OAI.NumberTheory.EllipticRank.Casting
