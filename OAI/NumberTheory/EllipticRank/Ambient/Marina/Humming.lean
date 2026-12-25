-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Listener
public import OAI.NumberTheory.EllipticRank.Inv.API.Mix
public import OAI.NumberTheory.EllipticRank.Inv.API.Reindex

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  Program.script Scenery.theater

namespace Production
variable (P : Production) {R : P.Shape}

abbrev delta (R : P.Shape) : (R.prod R).Hom R :=
  LinearMap.fst .. - LinearMap.snd ..

def diffSong (r : FQ.Voice R) (a : (R.prod R).Label) :=
  r.code (fun i => (a i).1) - r.code (fun i => (a i).2)

/-- A physical difference of songs depends only on the cyclic difference. -/
def Audible (x : P.Ore R) (r : FQ.Voice R) :=
  ∀ a b, P.hear (x.prod x) (P.delta R) a = P.hear (x.prod x) (P.delta R) b →
    P.diffSong r (P.call (x.prod x) a) = P.diffSong r (P.call (x.prod x) b)

lemma sing_le [DeskTheory.Laws P.theater.P] {x} {r : FQ.Voice R} (h : P.Plain (x.prod x))
    (a : P.Audible x r) {w} (hw : P.frame.Good w) :
    P.frame.joint x r w ≤ P.heardEnt (x.prod x) (P.delta R) := by
  have e : P.frame.joint x r w =
      P.reader.fresh ⟨(x.prod x).ctx,none,0,.exact 1 (P.diffSong r)⟩ w :=
    ((P.reader.blanket w).reindex ((x.prodView x).map P.frame.C.offer)
      none 0 (.exact 1 (fun u => r.code u.1 - r.code u.2))).symm
  rw [e,P.cold h hw]
  exact div_le_div_of_nonneg_right ((P.floor _).ent_mono a) (P.stage.E_pos _).le

end Production

namespace Run
variable (z : Run)

/-- Lifted voice, often integral. -/
abbrev Horn := z.feed.Voices

variable {R : z.feed.sig.Wire}

def Audible (x : z.Pool R) (r : z.Horn R) := Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Bundle (Production.frame (delta% (delta% ρ.1).2)).C (delta% ρ.2)) × Voice
  (delta% (delta% ρ.1).2)) (fun ρ => Production.Audible (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame
  (delta% ρ.2)).g) × Bundle (Production.frame (delta% (delta% ρ.1).2)).C (delta% ρ.2)) (fun ρ => Voice (delta% (delta% ρ.1).2)) (Horn z R) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g)
  (fun ρ => Bundle (Production.frame (delta% (delta% ρ.1).2)).C (delta% ρ.2)) (Pool z R) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame (delta% ρ.2)).g) (Input.shapes (feed z))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) (delta% R.1)) x) r)

set_option maxHeartbeats 4000000 in
/-- Difference audibility implies clearance. -/
lemma clear [z.toPlayhouse.OffBook] {x : z.Pool R} {r}
    (h : z.Feed x) (a : z.Audible x r) :
    z.feed.Clear x r := by
  let g := h.combine h
  let f : z.Via (Knobs.prod R R) R := Knobs.fst .. - Knobs.snd ..
  have low : ((z.rc (z.combine x x)).image f).dim ≤ (z.rc x).dim := by
    apply Zone.dim_mono
    rw [z.rc_combine h h]
    refine Zone.image_le_iff.mpr fun y hy => ?_
    rw [Zone.mem_prod] at hy
    unfold f; rw [HX.act_sub_map]
    exact Zone.sub_mem _ hy.1 hy.2
  have b := g.plain
  have s := z.score
  refine z.feed.clear_of h.fine fun w hw => ?_
  have le : z.feed.joint x r w ≤ z.heard (z.combine x x) f := by
    (suffices q0 : ∀ (P : Production) (capture : Shape (Production.frame P).g) {x : Bundle (Production.frame P).C capture} {r : Voice capture}, Production.Audible P x r → Production.Plain P (Bundle.prod x x) → Score
       (K := (Scenery.theater P.toScenery).K) (Theater.P (Scenery.theater P.toScenery)) P.K0 → ∀ (w : Oracle.World), Frame.Good (Production.frame P) w → Frame.joint (Production.frame P) x r w ≤ Production.heardEnt P (Bundle.prod x x)
       (HSub.hSub (α := Shape.Hom (Shape.prod capture capture) capture) (LinearMap.fst (Grid.𝕜 (Production.frame P).g) capture.Sig capture.Sig) (LinearMap.snd (Grid.𝕜 (Production.frame P).g) capture.Sig capture.Sig)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q6 := (Playhouse.showing z.toPlayhouse z.v).p
        let q9 := fixed Frame
        let q15 := Input.shapes (feed z)
        have q67 := @ieval._proof_1 Oracle.Worlds (fixed ℝ) (Input.joint (feed z) x r) w
        have q82 := @heard._proof_1 z (Knobs.prod R R) R (combine z x x) f
        have q94 := Input.instSubElMap._proof_1 (feed z) (Knobs.prod R R) R (Knobs.fst R R) (Knobs.snd R R)
        have q123 := fun (q1 : ShelfModel.Stage) => have q121 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q119 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q6 _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
          (frameOf._proof_1 q6) _ q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q8 :);
          have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q10 :); have q118 := (fun (q12 : Reidx q4.stage) (q13 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q4.run (q12.run i)))).g)
          (q14 : Rep q12.stage R.val q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ q9 (frameOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q6 _ _ (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q4) q12))) :);
          have q17 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q15 _ R.val _ q13 q16 q14 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q17 :); have q117 := (fun (q19 : Reidx q12.stage)
          (q20 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2 (q4.run (q12.run (q19.run i))))).C (q13 (q19.run i))) (q21 : Rep q19.stage x q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Production)
          (fixed Production) _ q6 _ (fun i => q2 (q4.run (q12.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q19) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _
          (frameOf._proof_1 q6) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run (q12.run (q19.run i))))) (@Transfer.Prog.models_empty q19.stage) q23 :);
          have q25 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q15 _ R.val _ (fun i => q13 (q19.run i)) q24 (@Rep.reidx _ q15 _ R.val q13 q14 q19) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q25 :);
          have q116 := (fun (q27 : Reidx q19.stage) (q28 : (i : ShelfModel.Sample) → Voice (q13 (q19.run (q27.run i)))) (q29 : Rep q27.stage r q28) => have q30 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q19) q27 :);
          have q31 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q12.run (q19.run (q27.run i))))) (@Transfer.Prog.models_empty q27.stage) q30 :); have q32 := (Rep.reidx
          (@Rep.reidx _ q15 _ R.val q13 q14 q19) q27 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q15 _ R.val _ (fun i => q13 (q19.run (q27.run i))) q31 q32 :);
          have q34 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z R) _ x _ (fun i => q20 (q27.run i)) q33 (Rep.reidx q21 q27) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2)
          (Horn z R) _ r _ q28 q34 q29 :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Audible ρ.1.1.1.2 ρ.1.2 ρ.2) _ _ q35 :); have q115 := (fun (q37 : Reidx q27.stage) (q38 : ∀ (i : ShelfModel.Sample), Production.Audible
          (q2 (q4.run (q12.run (q19.run (q27.run (q37.run i)))))) (q20 (q27.run (q37.run i))) (q28 (q37.run i))) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run
          (q12.run (q19.run (q27.run (q37.run i))))))) (@Transfer.Prog.models_empty q37.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q9 (frameOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q6 _ _
          (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ _ _ _ _ q30 q37))) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q15 _ R.val _ (fun i => q13 (q19.run (q27.run (q37.run i)))) q39
          (@Rep.reidx _ q15 _ R.val _ q32 q37) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q15 _ R.val _ (fun i => q13 (q19.run (q27.run (q37.run i)))) q40 (@Rep.reidx _ q15 _ R.val _ q32 q37) :);
          have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 (feed z) R.val R.val) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q12.run
          (q19.run (q27.run (q37.run i)))))) (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ _ _ _ _ q30 q37) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q15 _ ((Knobs.prod R R).val) _
          (fun i => Shape.prod (q13 (q19.run (q27.run (q37.run i)))) (q13 (q19.run (q27.run (q37.run i))))) q43 q42 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q15 _ R.val _ (fun i => q13 (q19.run (q27.run
          (q37.run i)))) q39 (@Rep.reidx _ q15 _ R.val _ q32 q37) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q15 _ R.val _ (fun i => q13 (q19.run (q27.run (q37.run i)))) q45 (Rep.reidx q32 q37) :);
          have q47 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) (Input.Ore (feed z) R) _ x _ (fun i => q20 (q27.run (q37.run i))) q46 (Rep.reidx (Rep.reidx q21 q27) q37) :); have q48 := (Transfer.Prog.models_push _
          (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) (Input.Ore (feed z) R) _ x _ (fun i => q20 (q27.run (q37.run i))) q47 (Rep.reidx (Rep.reidx q21 q27) q37) :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.prodOre._proof_2
          (feed z) R R x x) _ q48 :); have q50 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z (Knobs.prod R R))
          (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (Knobs.prod R R).val) (combine z x x)
          (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q12.run (q19.run (q27.run (q37.run i)))))⟩, Shape.prod (q13 (q19.run (q27.run (q37.run i)))) (q13 (q19.run (q27.run (q37.run i))))⟩) (fun i => Bundle.prod (q20 (q27.run (q37.run i))) (q20
          (q27.run (q37.run i)))) q44 q49 :); have q51 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Plain ρ.1.1.2 ρ.2) _ _ q50 :); have q114 := (fun (q52 : Reidx q37.stage) (q53 : ∀ (i : ShelfModel.Sample), Production.Plain (q2
          (q4.run (q12.run (q19.run (q27.run (q37.run (q52.run i))))))) (Bundle.prod (q20 (q27.run (q37.run (q52.run i)))) (q20 (q27.run (q37.run (q52.run i)))))) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Production)
          (fixed Production) _ z.p _ (fun i => q2 (q4.run (q12.run (q19.run (q27.run (q37.run (q52.run i))))))) (@Transfer.Prog.models_empty q52.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q30 q37) q52) :);
          have q55 := (Transfer.Prog.tr_readProp _ (fun ρ => Score (Theater.P (Scenery.theater ρ.2.toScenery)) ρ.2.K0) _ _ q54 :); have q113 := (fun (q56 : Reidx q52.stage) (q57 : ∀ (i : ShelfModel.Sample), Score (Theater.P (Scenery.theater
          (q2 (q4.run (q12.run (q19.run (q27.run (q37.run (q52.run (q56.run i)))))))).toScenery)) (q2 (q4.run (q12.run (q19.run (q27.run (q37.run (q52.run (q56.run i)))))))).K0) => have q60 := (Transfer.Prog.models_push _ (fun ρ =>
          Production) (fixed Production) _ q6 _ (fun i => q2 (q4.run (q12.run (q19.run (q27.run (q37.run (q52.run (q56.run i)))))))) (@Transfer.Prog.models_empty q56.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
          (@Rep.reidx _ _ _ _ _ q30 q37) q52) q56) :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q6) _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame
          (q2 (q4.run (q12.run (q19.run (q27.run (q37.run (q52.run (q56.run i))))))))) (@Transfer.Prog.models_empty q56.stage) q61 :); have q111 := (fun (q58 : ShelfModel.Sample → Oracle.World) (q59 : Rep q56.stage w q58) =>
          have q63 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ w _ q58 q62 q59 :); have q64 := (Transfer.Prog.tr_readProp _ (fun ρ => Frame.Good ρ.1.2 ρ.2) _ _ q63 :); have q110 := (fun (q65 : Reidx q56.stage)
          (q66 : ∀ (i : ShelfModel.Sample), Frame.Good (Production.frame (q2 (q4.run (q12.run (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i)))))))))) (q58 (q65.run i))) => have q68 := (Rep.reidx (@Rep.reidx _ _ _ _ _
          (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q30 q37) q52) q56) q65 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q6 _ (fun i => q2 (q4.run (q12.run (q19.run (q27.run (q37.run (q52.run
          (q56.run (q65.run i))))))))) (@Transfer.Prog.models_empty q65.stage) q68 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q6) _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _
          ((feed z).f) _ (fun i => Production.frame (q2 (q4.run (q12.run (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i)))))))))) (@Transfer.Prog.models_empty q65.stage) q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.2.g) q15 _ R.val _ (fun i => q13 (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i))))))) q71 (@Rep.reidx _ q15 _ R.val _ (@Rep.reidx _ q15 _ R.val _ (@Rep.reidx _ q15 _ R.val _ (Rep.reidx q32 q37) q52) q56) q65) :);
          have q73 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore (feed z) R) _ x _ (fun i => q20 (q27.run (q37.run (q52.run (q56.run (q65.run i)))))) q72 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _
          (@Rep.reidx _ _ _ x _ (Rep.reidx (Rep.reidx q21 q27) q37) q52) q56) q65) :); have q74 := (Rep.reidx (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q28 q29 q37) q52) q56) q65 :);
          have q75 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Input.Voices (feed z) R) _ r _ (fun i => q28 (q37.run (q52.run (q56.run (q65.run i))))) q73 q74 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Input.joint._proof_1 (feed z) R x r) _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q65.stage)
          (@Transfer.tr_std q65.stage Type Oracle.World) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q77 (@Transfer.tr_std q65.stage Type ℝ) :);
          have q79 := (@Transfer.Prog.models_push q65.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (fixed ℝ)) (Input.joint (feed z) x r) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i => Frame.joint (Production.frame
          (q2 (q4.run (q12.run (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i)))))))))) (q20 (q27.run (q37.run (q52.run (q56.run (q65.run i)))))) (q28 (q37.run (q52.run (q56.run (q65.run i)))))) q78 q76 :);
          have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ w _ (fun i => q58 (q65.run i)) q79 (Rep.reidx q59 q65) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval (Input.joint
          (feed z) x r) w) _ (fun i => Frame.joint (Production.frame (q2 (q4.run (q12.run (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i)))))))))) (q20 (q27.run (q37.run (q52.run (q56.run (q65.run i)))))) (q28 (q37.run (q52.run
          (q56.run (q65.run i))))) (q58 (q65.run i))) (@Transfer.Prog.models_empty q65.stage) (Transfer.Prog.rep_read _ _ _ _ _ q67 _ q80) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q15 _ R.val _ (fun i => q13
          (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i))))))) q71 (@Rep.reidx _ q15 _ R.val _ (@Rep.reidx _ q15 _ R.val _ (@Rep.reidx _ q15 _ R.val _ (Rep.reidx q32 q37) q52) q56) q65) :); have q84 := (Transfer.Prog.models_push _
          (fun ρ => Shape ρ.1.2.g) q15 _ R.val _ (fun i => q13 (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i))))))) q83 (@Rep.reidx _ q15 _ R.val _ (@Rep.reidx _ q15 _ R.val _ (@Rep.reidx _ q15 _ R.val _
          (Rep.reidx q32 q37) q52) q56) q65) :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 (feed z) R.val R.val) _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Production)
          (fixed Production) _ z.p _ (fun i => q2 (q4.run (q12.run (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i))))))))) (@Transfer.Prog.models_empty q65.stage) q68 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Shape
          (Production.frame ρ.2).g) q15 _ ((Knobs.prod R R).val) _ (fun i => Shape.prod (q13 (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i))))))) (q13 (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i)))))))) q86 q85 :);
          have q88 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.2).g) q15 _ R.val _ (fun i => q13 (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i))))))) q87 (@Rep.reidx _ q15 _ R.val _
          (@Rep.reidx _ q15 _ R.val _ (@Rep.reidx _ q15 _ R.val _ (Rep.reidx q32 q37) q52) q56) q65) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q15 _ R.val _ (fun i => q13 (q19.run (q27.run (q37.run (q52.run
          (q56.run (q65.run i))))))) q72 (@Rep.reidx _ q15 _ R.val _ (@Rep.reidx _ q15 _ R.val _ (@Rep.reidx _ q15 _ R.val _ (Rep.reidx q32 q37) q52) q56) q65) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.2.C ρ.1.2)
          (Input.Ore (feed z) R) _ x _ (fun i => q20 (q27.run (q37.run (q52.run (q56.run (q65.run i)))))) q89 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (Rep.reidx (Rep.reidx q21 q27) q37) q52) q56) q65) :);
          have q91 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) (Input.Ore (feed z) R) _ x _ (fun i => q20 (q27.run (q37.run (q52.run (q56.run (q65.run i)))))) q90 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _
          (@Rep.reidx _ _ _ x _ (Rep.reidx (Rep.reidx q21 q27) q37) q52) q56) q65) :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.prodOre._proof_2 (feed z) R R x x) _ q91 :); have q93 := (@Transfer.Prog.models_push q65.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z (Knobs.prod R R)) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Shape (Production.frame ρ.1.2).g) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q15
          (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (Knobs.prod R R).val) R.val) (combine z x x) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q12.run (q19.run (q27.run (q37.run (q52.run (q56.run
          (q65.run i))))))))⟩, Shape.prod (q13 (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i))))))) (q13 (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i)))))))⟩, q13 (q19.run (q27.run (q37.run (q52.run (q56.run
          (q65.run i))))))⟩) (fun i => Bundle.prod (q20 (q27.run (q37.run (q52.run (q56.run (q65.run i)))))) (q20 (q27.run (q37.run (q52.run (q56.run (q65.run i))))))) q88 q92 :); have q95 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.2.g) q15 _ ((Knobs.prod R R).val) _ (fun i => Shape.prod (q13 (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i))))))) (q13 (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i)))))))) q71 q85 :);
          have q96 := (Rep.reidx (@Rep.reidx _ q15 _ R.val _ (@Rep.reidx _ q15 _ R.val _ (Rep.reidx q32 q37) q52) q56) q65 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q15 _ R.val _ (fun i => q13 (q19.run (q27.run
          (q37.run (q52.run (q56.run (q65.run i))))))) q95 q96 :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_6 (feed z) R R) _ q89 :); have q99 := (@Transfer.Prog.models_push q65.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map (feed z) (Knobs.prod R R) R) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
          Shape ρ.1.2.g) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q9 Transfer.Prog.empty (feed z).f) (Knobs.prod R R).val) R.val) (Knobs.fst R R) (fun i =>
          ⟨⟨⟨PUnit.unit, Production.frame (q2 (q4.run (q12.run (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i)))))))))⟩, Shape.prod (q13 (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i))))))) (q13 (q19.run (q27.run (q37.run
          (q52.run (q56.run (q65.run i)))))))⟩, q13 (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i))))))⟩) (fun i => LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q4.run (q12.run (q19.run (q27.run (q37.run (q52.run (q56.run
          (q65.run i)))))))))).g) (q13 (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i))))))).Sig (q13 (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i))))))).Sig) q97 q98 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _
          (Input.knobs._proof_7 (feed z) R R) _ q89 :); have q101 := (@Transfer.Prog.models_push q65.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2)
          (Input.Map (feed z) (Knobs.prod R R) R) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map (feed z) (Knobs.prod R R) R) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q9 Transfer.Prog.empty (feed z).f)
          (Knobs.prod R R).val) R.val) (Knobs.fst R R)) (Knobs.snd R R) (fun i => ⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q4.run (q12.run (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i)))))))))⟩, Shape.prod (q13 (q19.run (q27.run
          (q37.run (q52.run (q56.run (q65.run i))))))) (q13 (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i)))))))⟩, q13 (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i))))))⟩, LinearMap.fst (Grid.𝕜 (Production.frame (q2
          (q4.run (q12.run (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i)))))))))).g) (q13 (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i))))))).Sig (q13 (q19.run (q27.run (q37.run (q52.run (q56.run
          (q65.run i))))))).Sig⟩) (fun i => LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q4.run (q12.run (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i)))))))))).g) (q13 (q19.run (q27.run (q37.run (q52.run (q56.run
          (q65.run i))))))).Sig (q13 (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i))))))).Sig) q99 q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (Input.Map (feed z) (Knobs.prod R R) R) _ f _
          (fun i => LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q4.run (q12.run (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i)))))))))).g) (q13 (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i))))))).Sig (q13 (q19.run
          (q27.run (q37.run (q52.run (q56.run (q65.run i))))))).Sig - LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q4.run (q12.run (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i)))))))))).g) (q13 (q19.run (q27.run (q37.run (q52.run
          (q56.run (q65.run i))))))).Sig (q13 (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i))))))).Sig) q93 (Transfer.Prog.rep_read _ _ _ _ _ q94 _ q101) :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ q82 _ q102 :);
          have q104 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (heard z (combine z x x) f) _ (fun i => Production.heardEnt (q2 (q4.run (q12.run (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i))))))))) (Bundle.prod (q20
          (q27.run (q37.run (q52.run (q56.run (q65.run i)))))) (q20 (q27.run (q37.run (q52.run (q56.run (q65.run i))))))) (LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q4.run (q12.run (q19.run (q27.run (q37.run (q52.run (q56.run
          (q65.run i)))))))))).g) (q13 (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i))))))).Sig (q13 (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i))))))).Sig - LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q4.run (q12.run
          (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i)))))))))).g) (q13 (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i))))))).Sig (q13 (q19.run (q27.run (q37.run (q52.run (q56.run (q65.run i))))))).Sig)) q81 q103 :);
          have q105 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q104 :); have q108 := (fun (q106 : ShelfModel.Sample) => q0 _ _ (q38 (q52.run (q56.run (q65.run q106)))) (q53 (q56.run (q65.run q106))) (q57 (q65.run q106)) _
          (q66 q106) :); (Transfer.doneBase q65.stage _ (Transfer.finish _ _ q105 q108) :) :); (Transfer.dischargeProof _ _ _ hw _ q64 q110 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56.stage Type Oracle.World) q111 :) :);
          (Transfer.dischargeProof _ _ _ s _ q55 q113 :) :); (Transfer.dischargeProof _ _ _ b _ q51 q114 :) :); (Transfer.dischargeProof _ _ _ a _ q36 q115 :) :); (Transfer.discharge _ _ (Horn z R) _ _ q26 q116 :) :);
          (Transfer.discharge _ _ (Pool z R) _ _ q18 q117 :) :); (Transfer.discharge _ _ q15 _ _ q11 q118 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q119 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q121 :)
        exact Transfer.doneClose _ _ q123); clear x r h a g low b s w hw; intro P capture x r a b s w hw)
    have := s.laws
    exact P.sing_le b a hw
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := ieval (Input.joint (feed z) x r) w - Input.normOre (feed z) x
   let q6 := max q5 0
   let q7 := Tropic.Step.zero q4
   let q8 := Tropic.Op.sub q4 q6 q7
   have q9 := Input.instLightGMarks (Playhouse.input z.toPlayhouse z.v)
   let q10 := Tropic.Step.one q4
   let q11 : (Tropic.Basis q4) := { base := 29, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Input.normOre (Playhouse.input z.toPlayhouse z.v) x - Scale.R.val (Zone.dim ((press z).ingot x))) (Tropic.fork q4 1
                                      (fun h => q10) fun h => q6)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q8) fun h => q5) (Tropic.fork q4 5 (fun h => Input.normOre (feed z) x) fun h => ieval (Input.joint (feed z) x r) w)))
                                      (Tropic.fork q4 10 (Tropic.fork q4 8 (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 q6 q5) fun h => q7) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (Scale.R.val (Zone.dim (Zone.image (rc z
     (combine z x x)) f))) (Scale.R.val (Zone.dim (rc z x)))) fun h => Scale.R.val (Zone.dim (rc z x)))) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => Scale.R.val (Zone.dim (Zone.image (rc z (combine z x x)) f))) fun h => Tropic.Op.sub q4
     (ieval (Input.joint (feed z) x r) w) (heard z (combine z x x) f)) (Tropic.fork q4 13 (fun h => heard z (combine z x x) f) fun h => Scale.R.val (Zone.dim (Zone.image (rc z (combine z x x)) f)) - heard z (combine z x x) f))) }
   have q12 := Tropic.spot_intro q4 q11 7 (Tropic.Op.sub q4 q6 q5) 29 rfl rfl
   have q13 := Tropic.Lin.radd _ _ _ _ q12 _ _ (Tropic.spot_intro q4 q11 4 q5 29 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 q6 29 rfl rfl) (Tropic.Op.subRow q4 q6 q5)
   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 3 q8 29 rfl rfl) _ _ (Tropic.spot_intro q4 q11 8 q7 29 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 q6 29 rfl rfl) (Tropic.Op.subRow q4 q6 q7)
   have q15 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.rzNeg _ _ _ q14)
   have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ q5 _ (@Tropic.spot_intro q4 _ 4 q5 29 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 5 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 29 rfl rfl)
     (@Tropic.Op.subRow q4 _ _))) _ q15
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 14 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 13 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 11 _ 29 rfl rfl)
     (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 0 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 10 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 5 _ 29 rfl rfl)
     (@Tropic.Op.subRow q4 _ _)))
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q11 _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 9 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 10 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 11 _ 29 rfl rfl)
     (@Tropic.Op.subRow q4 _ _)) _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 12 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 13 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 6 _ 29 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ q17
   have q19 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q18)
   have q20 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q7)
   have q21 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q11 8 q7 29 rfl rfl) q20
   have q23 := Tropic.Lin.ofGood _ _ false q6 true _ _ (Tropic.spot_intro q4 q11 8 q7 29 rfl rfl) rfl
   let q30 := Q 300000000
   have q32 := fun (q29 : Tropic.Good q4 false false q30) => @Iff.mp (0 < q30) (¬Tropic.Good q4 true true q30) (Tropic.Op.ltNot q4 q7 q30) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q30 true q29)
   have q33 := Tropic.Step.cmp_link q4 (Scale.v (base z).r) q30 q10 (@And.right _ _ (@QS_cmp _)) q32
   have q39 := Tropic.spot_intro q4 q11 9 (Tropic.Op.sub q4 (Scale.R.val (Zone.dim (Zone.image (rc z (combine z x x)) f))) (Scale.R.val (Zone.dim (rc z x)))) 29 rfl rfl
   have q40 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Scale.R.val (Zone.dim (Zone.image (rc z (combine z x x)) f))) (Scale.R.val (Zone.dim (rc z x))))) (@Tropic.Op.leSub q4 _ _) (@Iff.mp _ _ (@RTrop.le _ _ _) low)
   have q41 := Tropic.spot_intro q4 q11 12 (Tropic.Op.sub q4 (ieval (Input.joint (feed z) x r) w) (heard z (combine z x x) f)) 29 rfl rfl
   have q42 := Tropic.Op.leSub q4 (ieval (Input.joint (feed z) x r) w) (heard z (combine z x x) f)
   have q43 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (ieval (Input.joint (feed z) x r) w) (heard z (combine z x x) f))) q42 le
   have q44 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q39 q40) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q41 q43)
   have q50 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))) 1))) 29 rfl rfl
   let q53 := Tropic.Step.two q4
   have q80 := Tropic.spot_intro q4 q11 0 (Input.normOre (Playhouse.input z.toPlayhouse z.v) x - Scale.R.val (Zone.dim ((press z).ingot x))) 29 rfl rfl
   have q81 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (feed z).G) q10 (Input.normOre (Playhouse.input z.toPlayhouse z.v) x - Scale.R.val (Zone.dim ((press z).ingot x)))) (@Iff.refl _) (Mill.dim_ingot ((press z).toMill) (Feed.fine h))
   have q82 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))))) 29 rfl rfl
   have q84 := fun (q1 : ¬AlmostLE (Scale.v (feed z).G) (ieval (Input.joint (feed z) x r) w) (Input.normOre (feed z) x)) => have q28 := (fun (q27 : ¬Tropic.Cmp q4 (Scale.v (feed z).G) q10 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :);
     have q34 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q33 :); have q36 := (fun (q22 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q6 q5)) => have q24 := (Tropic.Lin.ofGood _ _ false q6 true _ _
     (Tropic.spot_intro q4 q11 3 q8 29 rfl rfl) (Tropic.Op.maxComp q4 q5 q7 q22) :); have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q24 :);
     have q26 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q11 _ q6 _ q14) _ q25 :); (Tropic.Lin.finish q4 q11 false q6 true (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q4 q11 2 q6 29 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))) q26 0 (@Tropic.checked q4 q11 _ 29 rfl rfl) q34 :) :); have q37 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q36) :); have q38 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 29 8)) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q12 q37) :); have q52 := (fun (q46 : Tropic.Good q4 false false q8) =>
     have q47 := (Tropic.Lin.ofGood _ _ false q6 true _ _ (Tropic.spot_intro q4 q11 3 q8 29 rfl rfl) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) q23 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 3))) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q11 _ q6 _ q14) _ q48 :); (Tropic.Lin.finish q4 q11 false q6 true (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q4 q11 2 q6 29 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))) q49 0 q50 q34 :) :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q10 29 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 q6 29 rfl rfl)
     (Classical.byContradiction q28) q33 (Tropic.Mag.rootMark q4 (Scale.v (feed z).G)) :); have q61 := (fun (q56 : ¬Tropic.Cmp q4 q53 q6 q8) => have q57 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q4 q11 3 q8 29 rfl rfl) q56 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q57 :);
     have q59 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q11 _ q6 _ q14) _ q58 :); (Tropic.Lin.finish q4 q11 false q6 true (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q4 q11 2 q6 29 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))) q59 0 q50 q34 :) :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 2 q6 29 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 q8 29 rfl rfl)
     (Classical.byContradiction q61) q34 (Tropic.Mag.twoMark q4 (Scale.v (feed z).G)) :); have q65 := (fun (q45 : Tropic.Promo q4 false q8 (Scale.R.val (Zone.dim (Zone.image (rc z (combine z x x)) f)) - heard z (combine z x x) f)) =>
     have q54 := (Tropic.Step.cmp_link _ q53 _ _ (@Tropic.Step.promo_cmp q4 q8 _ _ q45) q52 :); have q63 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q11 _ q53 q8 _ (Tropic.spot_intro q4 q11 3 q8 29 rfl rfl) _ _
     (@Tropic.spot_intro q4 q11 14 _ 29 rfl rfl) (@Tropic.Step.promo_cmp q4 q8 _ _ q45) q52 (@Tropic.Mag.twoMark q4 _)) _ q62 :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 q11 14 _ 29 rfl rfl) _ _
     (Tropic.spot_intro q4 q11 1 q10 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@size_image z _ R _ g f)) q54 _ (Tropic.Mag.plus _ _ _ _ q55 _ q63) (@Tropic.checked q4 q11 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q64 :) :);
     have q66 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q4 q11 14 _ 29 rfl rfl) q65 :); have q75 := (fun (q69 : Tropic.Good q4 true true q8) => have q70 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q4 q5 q7) q69 :);
     have q71 := (Tropic.Lin.ofGood _ _ false q6 true _ _ (Tropic.spot_intro q4 q11 3 q8 29 rfl rfl) q70 :); have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) q23 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 3))) q71 :); have q73 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q11 _ q6 _ q14) _ q72 :); (Tropic.Lin.finish q4 q11 false q6 true (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q4 q11 2 q6 29 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))) q73 0 q50 q34 :) :); have q77 := (fun (q2 : ¬Tropic.Promo q4 false q8 (Input.normOre (Playhouse.input z.toPlayhouse z.v) x - Scale.R.val (Zone.dim
     ((press z).ingot x)))) => have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 14)) q66 (Tropic.Pack.spot (Nat.pow 29 0)) (@Tropic.Lin.ofNotPromo q4 q11 q8 _ _ _ (@Tropic.spot_intro q4 q11 0 _ 29 rfl rfl) q2) :);
     have q68 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q19 _ q38) _ (Tropic.Lin.plus _ _ _ _ _ q44 _ q67) :); (Tropic.Lin.finish q4 q11 true q8 true (Tropic.Pack.spot (Nat.pow 29 3)) (@Tropic.spot_intro q4 _ 3 q8 29 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 0))))) q68 0 (@Tropic.checked q4 q11 _ 29 rfl rfl) q75 :) :); have q78 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q77) :); have q79 := (Tropic.Mag.plus _ _ _ _ q55 _
     (@Tropic.Mag.plus q4 q11 _ _ (@Tropic.Mag.weak q4 q11 _ q53 q8 _ (Tropic.spot_intro q4 q11 3 q8 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 0 _ 29 rfl rfl) q78 q52 (Tropic.Mag.twoMark q4 (Scale.v (feed z).G))) _ q62) :);
     have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ q80 _ _ (Tropic.spot_intro q4 q11 1 q10 29 rfl rfl) q81 (Tropic.Step.cmp_link _ q53 _ _ q78 q52) _ q79 q82 :); (Tropic.Mag.finish _ _ q83 :)
   exact Classical.byContradiction q84)

end Run

end OAI.NumberTheory.EllipticRank.Casting
