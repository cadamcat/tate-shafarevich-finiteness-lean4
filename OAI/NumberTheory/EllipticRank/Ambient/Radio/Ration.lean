-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Ambient.Radio.DepthChart
public import OAI.NumberTheory.EllipticRank.Ambient.Radio.SignalFlag

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Run
open Filter
variable [PrismAPI] (z : Run) [z.toPlayhouse.OffBook]
    {p : HPrime} {o : Obs z.G} (hp : z.cfg.Has p)
include hp

abbrev hood (p : HPrime) (m : z.Mask) := z.mute p z.mast (z.blind z.bull m)

lemma sonar_blind {a : z.H.Pin o z.Sock} {m}
    (ha : a ∈ₕ z.flood p z.mast) (h : a ∈ₕ z.hood p m) :
    ∀ᶠ ω in z.sonar p o, z.morse hp ω.cell ∈ m →
      ω.color (z.H.act z.pull a) ∈ₗ z.cfg.sea := by
  refine z.sonar_reach z.aboard ha (fun b g k => ?_)
  filter_upwards [k.blind hp (m := m) h z.pull,
    z.reading z.aboard ha hp k (b.bench.short_cube z.size_master k.projects)] with D l e
  exact fun hm => e.holds.mpr (l hm)

omit hp [PrismAPI] [z.toPlayhouse.OffBook] in
private lemma flip (m : z.Mask) (l : z.feed.loc) (h : l ∉ m) : l ∈ z.feed.flip m := by
  (suffices q0 : ∀ (capture : Production) (m : (Production.frame capture).K.V → Prop) (l : (Production.frame capture).K.V), ¬m l → ¬m l from (by
      set_option backward.isDefEq.respectTransparency false in
      have q4 := frameOf._proof_1 ((Playhouse.showing z.toPlayhouse z.v).p)
      let q8 := Input.loc (feed z)
      let q10 := fixed Prop
      let q33 := Input.flip (feed z) m
      have q54 := fun (q1 : ShelfModel.Stage) => have q52 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q5 := (Transfer.Prog.rep_read _ _ _ _ _ q4 _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
        (@Transfer.Prog.models_empty q1) q3) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 i)) (@Transfer.Prog.models_empty q1) q5 :);
        have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => (Production.frame (q2 i)).K.V)
        (@Transfer.Prog.models_empty q1) q7 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => Prop) q9 (@Transfer.tr_std q1 Type Prop) :); have q12 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q51 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → (Production.frame (q2 (q13.run i))).K.V → Prop) (q15 : Rep q13.stage m q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q4 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 _ _ _ q2 q3 q13))) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q16 :); have q50 := (fun (q18 : Reidx q13.stage)
        (q19 : (i : ShelfModel.Sample) → (Production.frame (q2 (q13.run (q18.run i)))).K.V) (q20 : Rep q18.stage l q19) => have q21 := (Transfer.Prog.rep_read _ _ _ _ _ q4 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q18.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q13) q18)) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q13.run
        (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _
        (fun i => (Production.frame (q2 (q13.run (q18.run i)))).K.V) (@Transfer.Prog.models_empty q18.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => Prop) q24
        (@Transfer.tr_std q18.stage Type Prop) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q8 q10) _ m _ (fun i => q14 (q18.run i)) q25 (@Rep.reidx _ _ _ m q14 q15 q18) :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q8 _ l _ q19 q26 q20 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q8 q10 m l) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Prop) q10 _
        (ieval m l) _ (fun i => q14 (q18.run i) (q19 i)) (@Transfer.Prog.models_empty q18.stage) q28 :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q29 :); have q48 := (fun (q31 : Reidx q18.stage)
        (q32 : ∀ (i : ShelfModel.Sample), ¬q14 (q18.run (q31.run i)) (q19 (q31.run i))) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ ((Playhouse.showing z.toPlayhouse z.v).p) _ (fun i => q2 (q13.run
        (q18.run (q31.run i)))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q18) q31) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i =>
        Production.frame (q2 (q13.run (q18.run (q31.run i))))) (@Transfer.Prog.models_empty q31.stage) (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q34) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q35 :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => (Production.frame (q2 (q13.run (q18.run (q31.run i))))).K.V) (@Transfer.Prog.models_empty q31.stage) q36 :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => Prop) q37 (@Transfer.tr_std q31.stage Type Prop) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.flip._proof_1
        (feed z) m) _ (@Transfer.Prog.models_push _ _ _ _ _ m _ _ q35 (@Rep.reidx _ _ _ m _ (@Rep.reidx _ _ _ m q14 q15 q18) q31)) :); have q40 := (@Transfer.Prog.models_push q31.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        ρ.1.2 → ρ.2) (Arr q8 q10) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q8) q10) q33 (fun i =>
        ⟨⟨PUnit.unit, (Production.frame (q2 (q13.run (q18.run (q31.run i))))).K.V⟩, Prop⟩) (fun i v => ¬q14 (q18.run (q31.run i)) v) q38 q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q8 _ l _ (fun i => q19
        (q31.run i)) q40 (@Rep.reidx _ q8 _ l q19 q20 q31) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q8 q10 q33 l) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Prop) q10 _ (ieval q33 l) _ (fun i =>
        ¬q14 (q18.run (q31.run i)) (q19 (q31.run i))) (@Transfer.Prog.models_empty q31.stage) q42 :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q43 :); have q46 := (fun (q45 : ShelfModel.Sample) => q0 _ _ _ (q32 q45) :);
        (Transfer.doneBase q31.stage _ (Transfer.finish (l ∈ q33) _ q44 q46) :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not (l ∈ m) _ q30) q48 :) :); (Transfer.discharge _ _ q8 _ _ q17 q50 :) :); (Transfer.discharge _ _
        (Mask z) _ _ q12 q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q52 :)
      exact Transfer.doneClose _ _ q54); clear m l h; intro capture m l h); exact h

lemma sonar_prune [z.Starry] {U : z.H.Zone z.String} {i : z.Bit o}
    (l : U ≤ z.fleet p) (hi : i ∈ₕ U) (f : IPred (z.cfg.k.fin p)) :
    ∃ j, j ∈ₕ U ∧ ∀ᶠ ω in z.sonar p o, Same z.cfg.sea
      ((z.cfg.prune (z.cfg.placeFlag f)).hit (ω.color i)) (ω.color j) := by
  obtain ⟨m,e⟩ := z.morse_exists hp f
  obtain ⟨x,hx,rfl⟩ := (z.anchor p).lift (l hi)
  let W := (z.flood p z.mast).whereIn z.pull U
  have eq : (W ⊓ z.hood p m) ⊔ (W ⊓ z.hood p (z.feed.flip m)) = W :=
    z.press.mute_split _ z.aboard.listen m W (by intro _ _ h; exact (Zone.mem_whereIn.mp h).1)
  have h : x ∈ₕ W := Zone.mem_whereIn.mpr ⟨hx,hi⟩
  rw [← eq,Zone.mem_sup] at h
  obtain ⟨a,ha,b,hb,rfl⟩ := h
  rw [Zone.mem_inf,Zone.mem_whereIn] at ha hb
  rw [HX.act_add]
  refine ⟨_,hb.1.2,?_⟩
  filter_upwards [z.sonar_add hp (l ha.1.2) (l hb.1.2),
    z.sonar_blind hp ha.1.1 ha.2, z.sonar_blind hp hb.1.1 hb.2]
    with ω add pa pb

  by_cases k : ω.cell ∈ z.cfg.placeFlag f
  · rw [z.cfg.prune_on k]
    apply add.trans
    rw [Same,add_sub_cancel_right]
    exact pa ((e _).mp k)
  · rw [z.cfg.prune_off k]
    apply Same.symm
    rw [Same,sub_zero]
    rw [e] at k
    exact pb (z.flip _ _ k)

end Run

end OAI.NumberTheory.EllipticRank.Casting
