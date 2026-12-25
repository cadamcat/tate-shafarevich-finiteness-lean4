-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Shuttle.Relay
public import OAI.NumberTheory.EllipticRank.Desk.Roost

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
set_option synthInstance.maxSize 4096

set_option allowUnsafeReducibility true
attribute [local reducible] Knobs.prod Knobs.pi FQ.Zoom.high FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  Performance.padWire Performance.rawWire
set_option backward.isDefEq.respectTransparency false

namespace Roost
open FQ
variable (z : Roost) {x y : ℝˢ} {s : Slot}

/-- Middle solo used as intermediate. -/
abbrev S := z.piece.plates .mid .solo
abbrev W := z.M.Width

theorem drop_trace (a : (z.showing .mid).U) :
    z.chute.drop (a := (z.showing .mid).pairWire) (z.traceMask .high a) = z.traceMask .mid a :=
  z.chute.drop_ingot ((z.showing .mid).fine_note _)

theorem drop_pins (a : (z.showing .mid).U) :
    z.chute.drop (a := @Knobs.prod (z.input .mid).knobs (z.rawWire .mid) (z.rawWire .mid)) (z.pins .high a) =
      z.pins .mid a := by
  unfold Playhouse.pins; rw [ ←z.drop_trace, ←z.chute.drop_image]
  rfl

theorem drop_pin (a : (z.showing .mid).U) :
    z.chute.drop (a := z.rawWire .mid) (z.pin .high a) = z.pin .mid a := by
  unfold Playhouse.pin; rw [ ←z.drop_pins, ←z.chute.drop_image]
  rfl

/-- Drop section from high solo to middle solo. -/
def solo (wx : z.W x) : Shuttle z.chute (z.H.V x) (z.S.V x) where
  toCable := Cable.plain z.chute (z.rawWire .mid)
  num := by
    change (Cable.plain z.chute (z.rawWire .mid)).zip (z.H.v x) = z.S.v x
    rw [Cable.zip_plain,z.signed.solo .mid wx,z.signed.solo .high wx]
    exact z.drop_pin _
  den := Cable.zip_bot _

local instance localH : (z.H.V x).Lucid := ⟨rfl⟩
local instance localS : (z.S.V x).Lucid := ⟨rfl⟩
local instance localM : (z.M.V x).Lucid := ⟨rfl⟩

/-- Likewise on powers. Sections at chorus agree with powers of solo by `Signed`. -/
def choir (wx : z.W x) : Shuttle z.chute ((z.H.V x).pow Chorus) (z.M.V x) where
  toCable := ((z.solo wx).pow Chorus).toCable
  num := ((z.solo wx).pow Chorus).num.trans (by
    rw [Obj.pi_num (hX := by exact fun I => plot_fun fun J r x_1 a => legal_auto (Sheets.V (S z).toSheets x) J)]
    exact (z.signed.chorus .mid wx).symm)
  den := by
    let := Obj.Lucid.pow (z.H.V x) Chorus
    rw [Obj.Lucid.den, Cable.zip_bot]

/-- Thus relate high-solo to middle-chorus sections by a relay. -/
def link (wx : z.W x) : Relay z.chute Chorus (z.H.V x) (z.M.V x) :=
  Relay.lift (z.choir wx)

/-- Forget the product spelling's redundant id action. -/
theorem send_anchor (wx : z.W x) (wy : z.W y) (R : (z.H.V x ×ₕ z.H.V y).Sub) :
    (((z.solo wx).prod (z.solo wy)).send R).zone =
    z.chute.drop (a := @Knobs.prod (z.input .mid).knobs (z.rawWire .mid) (z.rawWire .mid)) R.zone := by
  rw [Shuttle.zone,Cable.zip]
  congr 1
  change R.zone.image (Knobs.Arr.prod (Knobs.id z.H.w) (Knobs.id z.H.w)) = R.zone
  ext; simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_rollIm, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_join, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom,act_prod]

theorem ear_desc (wx : z.W x) (i : Chorus) :
    Descends (z.M.V x) (z.S.V x) (z.ear .mid i) := by
  constructor
  · change (z.M.v x).image _ ≤ (z.S.V x).num
    rw [z.signed.chorus .mid wx,Zone.image_le_iff]
    intro p hp
    have : z.M.G.Small Chorus := inferInstance
    rw [Zone.mem_pi (hW := by exact fun I => plot_fun fun J r x a => legal_auto (Chassis.w (Showpiece.plates z.piece View.mid Rack.solo).toChassis) J)
      (hU := by exact fun I => plot_fun fun J r x_1 a => legal_auto (Sheets.v (Showpiece.plates z.piece View.mid Rack.solo).toSheets x) J)] at hp
    exact hp i
  · rw [Obj.Lucid.den,Zone.image_bot]

/-- Read a chorus section coordinate at solo. -/
def listen (wx : z.W x) (i : Chorus) := (z.ear_desc wx i).hom

theorem listen_raw (wx : z.W x) (i : Chorus) (u : (z.M.V x).El ⊤) :
    ((z.listen wx i) u).raw = u.raw.eval i :=
  Obj.El.raw_hom _ _

theorem listen_run (wx : z.W x) (i : Chorus) :
    (z.choir wx).run (z.solo wx) (Hom.eval (fun _ => z.H.V x) i) = z.listen wx i := by
  apply Shuttle.Knot.run
  exact ⟨Spell.eval _ i, Spell.ofDesc (z.ear_desc wx i), (z.solo wx).eval_square i⟩

/-- Criterion for transferring section maps. Transfer solo-solo, then check coordinatewise.
See uses for signed graphs and struts below. -/
theorem heard (wx : z.W x) (wy : z.W y)
    {f : z.H.V x ⟶ₕ z.H.V y} {g : z.S.V x ⟶ₕ z.S.V y} {b : z.M.V x ⟶ₕ z.M.V y}
    (fg : (z.solo wx).run (z.solo wy) f = g)
    (ears : ∀ i, (z.listen wy i).comp b = g.comp (z.listen wx i)) :
    (z.link wx).Runs (z.link wy) f b := by
  have : z.M.G.Small Chorus := inferInstance
  unfold Relay.Runs link; rw [Relay.lift_run]
  apply Hom.ext; intro u
  apply Obj.El.raw_inj.mp
  refine Pin.pi_ext (hW := by exact fun I => plot_fun fun J r x a => legal_auto (Playhouse.rawWire z.toPlayhouse View.mid) J) fun i => ?_
  rw [←z.listen_raw wy, ←z.listen_raw wy, ←Hom.comp_apply,←Hom.comp_apply,ears,
    ←fg,←z.listen_run wy, ←z.listen_run wx,
    ←Shuttle.run_comp,←Shuttle.run_comp]
  rw [show (Hom.eval (fun _ => z.H.V y) i).comp (f.pow Chorus) =
    f.comp (Hom.eval _ i) from Hom.ext fun _ => by simp]

theorem link_pin (wx : z.W x) (wy : z.W y)
    {f : z.H.V x ⟶ₕ z.H.V y} {g : z.S.V x ⟶ₕ z.S.V y} {b : z.M.V x ⟶ₕ z.M.V y}
    (a : (z.showing .mid).U)
    (hf : f.graph.zone = z.pins .high a)
    (hg : g.graph.zone = z.pins .mid a)
    (ears : ∀ i, b.graph.zone.image ((z.ear .mid i).prod (z.ear .mid i)) ≤ g.graph.zone) :
    (z.link wx).Runs (z.link wy) f b := by
  apply z.heard (g := g)
  · apply Hom.graph_injective
    apply Obj.Sub.zone_injective
    rw [←Shuttle.send_graph,z.send_anchor,hf,hg]
    exact z.drop_pins _
  · intro i; apply Hom.ext; intro u
    rw [Hom.comp_apply,Hom.comp_apply,eq_comm,←Hom.pair_mem_graph,←Obj.El.raw_sub_mem]
    apply ears i
    apply Zone.mem_image.mpr
    refine ⟨(u.pair (b u)).raw, by rw [Obj.El.raw_sub_mem]; simp, ?_⟩
    simp [act_prod,listen]

theorem link_ev (hs : z.M.Extra s) (wx : z.W x) :
    (z.link wx).Runs (z.link (z.lit.matinee hs)) (z.H.ev s x) (z.M.ev s x) := by
  have p := z.signed.ev .high (s := s) (Or.inr hs) wx
  have q := z.signed.ev .mid (Or.inr hs) wx
  exact z.link_pin (g := z.S.ev s x) _ _ (z.t.card s x 1) p.solo q.solo q.ear

theorem link_br (hs : z.M.Live s) {A} (ha : z.M.CheapB A) :
    (z.link hs.mu).Runs (z.link hs.mu) (z.H.br s A) (z.M.br s A) := by
  have p := z.signed.br .high (s := s) hs ha
  have q := z.signed.br .mid hs ha
  exact z.link_pin (g := z.S.br s A) _ _ (z.t.card s s.mu A) p.solo q.solo q.ear

theorem link_strut (wx : z.W x) (wy : z.W y)
    (A : z.M.intGrid)
    (hf : Descends (z.H.V x) (z.H.V y) (z.strut .high A))
    (hg : Descends (z.S.V x) (z.S.V y) (z.strut .mid A))
    (hb : Descends (z.M.V x) (z.M.V y) (z.bank .mid .big A)) :
    (z.link wx).Runs (z.link wy) hf.hom hb.hom := by
  apply z.heard (g := hg.hom)
  · apply Shuttle.Knot.run
    refine ⟨Spell.ofDesc hf,Spell.ofDesc hg,fun u => ?_⟩
    change z.H.C.act (Knobs.id _) (z.H.C.act (z.strut .high A) u) =
      z.H.C.act (z.strut .high A) (z.H.C.act (Knobs.id _) u)
    simp
  · intro i
    apply Hom.ext; intro u
    apply Obj.El.raw_inj.mp
    rw [Hom.comp_apply, Hom.comp_apply, z.listen_raw, Obj.El.raw_hom, Obj.El.raw_hom, z.listen_raw]
    exact Pin.eval_act_block (hW := by exact fun I => plot_fun fun J r x a => legal_auto (Chassis.w (S z).toChassis) J) (hZ := by exact fun I => plot_fun fun J r x a => legal_auto (Chassis.w (S z).toChassis) J)
      (hf := by exact fun I => plot_fun fun J r x a => legal_auto (Playhouse.strut z.toPlayhouse View.mid A) J) (C := z.M.C) (W := fun _ : Chorus => z.S.w)
      (Z := fun _ => z.S.w) (f := fun _ => z.strut .mid A) (x := u.raw) (i := i)

theorem passM {A} (h : z.H.Pass x y A) : z.M.Pass x y A :=
  ⟨h.left,h.right,h.ok,by
    change x + z.H.ht A ≤ₐ[z.M.sharp.v] y
    have e : z.M.sharp ≤ z.H.sharp := by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 := (M z).sharp
                                          let q3 := (H z).toSettings
                                          let q4 := q3.sharp
                                          have q5 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
                                          have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                          let q8 := Tropic.Step.one q7
                                          have q9 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 300000000) (Q 400000000) q8) (@Iff.refl _) (Q_gap q5)
                                          have q10 := Tropic.Step.cmp_link q7 (Scale.v q3.h) (Q 400000000) q8 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                          have q11 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 17) 50 rfl)
                                          have q12 := @Iff.mp _ (¬Tropic.Cmp q7 (Ej 17) (Ej 50) q8) (@Iff.refl _) q11
                                          let q13 := Scale.v q4
                                          have q14 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.h) q13 q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
                                          let q15 := Tropic.Step.two q7
                                          let q16 := Scale.v (EjS 50)
                                          let q17 := Tropic.Step.cost q7 q16
                                          let q18 := Scale.v q2
                                          let q19 : (Tropic.Basis q7) := { base := 9, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q17) fun h => Tropic.Step.cost q7 q13) (Tropic.fork q7 2 (fun h => q13)
                                                                             (Tropic.fork q7 3 (fun h => q16) fun h => q8))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Ej 50) fun h => q18) (Tropic.fork q7 7 (fun h => Scale.v (EjS 17))
                                            (Tropic.fork q7 8 (fun h => Tropic.Op.sub q7 q13 q16) fun h => Tropic.Op.sub q7 q18 (Scale.v (EjS 17))))) }
                                          have q20 := Tropic.spot_intro q7 q19 1 (Tropic.Step.cost q7 q13) 9 rfl rfl
                                          have q21 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Ej 17) q13)
                                          have q22 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q7 q19 2 q13 9 rfl rfl) _ _ q20 (Tropic.Step.cost_lb q7 q13) (Tropic.Step.cmp_z _ _ _ _ q14) q21
                                          have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ _ _ (@Tropic.spot_intro q7 _ 1 _ 9 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ (@Tropic.Mag.rootMark q7 _))) _ q22
                                          have q25 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q19 4 q8 9 rfl rfl)
                                          have q26 := Tropic.Mag.ofUnit _ _ (Ej 17) _ (Tropic.Mag.negUnit _ _ _ q25)
                                          have q29 := fun (q27 : Tropic.Good q7 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q27)
                                          have q34 := fun (q24 : Tropic.Cmp q7 q15 q17 q8) => have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q17 9 rfl rfl) _ _ (Tropic.spot_intro q7 q19 4 q8 9 rfl rfl) q24 q29
                                            (Tropic.Mag.twoMark q7 (Ej 17)) :); have q31 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q17 9 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q26 _ q30)
                                            (@Tropic.checked q7 q19 _ 9 rfl rfl) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 5 (Ej 50) 9 rfl rfl) _ _ (Tropic.spot_intro q7 q19 4 q8 9 rfl rfl) (@And.right _ _
                                            (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12) q31 :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 4 q8 9 rfl rfl) _ _ (Tropic.spot_intro q7 q19 5
                                            (Ej 50) 9 rfl rfl) q12 q10 _ q32 (@Tropic.checked q7 q19 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q33 :)
                                          have q35 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q7 q19 0 q17 9 rfl rfl) _ _ (Tropic.spot_intro q7 q19 3 q16 9 rfl rfl) (Tropic.Step.cost_ub _ _ q34) q29 q21
                                          have q38 := Tropic.Lin.ofGood _ _ false q16 true _ _ (@Tropic.spot_intro q7 q19 8 _ 9 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q13 q16) rfl)
                                          have q42 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 8 _ 9 rfl rfl) q16 _
                                            (Tropic.spot_intro q7 q19 3 q16 9 rfl rfl) q13 _ (Tropic.spot_intro q7 q19 2 q13 9 rfl rfl) (@Tropic.Op.subRow q7 q13 q16)))
                                          have q44 := Tropic.spot_intro q7 q19 8 (Tropic.Op.sub q7 q13 q16) 9 rfl rfl
                                          have q45 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q13 q16)) (Tropic.Op.eqSub q7 q13 q16) rfl
                                          have q48 := fun (q41 : ¬Tropic.Cmp q7 q15 q13 q16) => have q43 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q19 3 q16 9 rfl rfl) q41 :); have q46 := (Tropic.Lin.plus _ _ _ _
                                            (Tropic.Pack.spot (Nat.pow 9 3)) q43 (Tropic.Pack.spot (Nat.pow 9 8)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q44 q45) :);
                                            (Tropic.Lin.finish q7 q19 false q13 false (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q7 q19 2 q13 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 9 8)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot
                                               (Nat.pow 9 8)))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q46) 0 (@Tropic.checked q7 q19 _ 9 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q14) :)
                                          have q49 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) (Tropic.Step.cmp_z _ _ _ _ q14)
                                          have q51 := fun (q36 : ¬Tropic.Cmp q7 q15 q16 q13) => have q37 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q19 2 q13 9 rfl rfl) q36 :); have q39 := (Tropic.Lin.plus _ _ _ _
                                            (Tropic.Pack.spot (Nat.pow 9 2)) q37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q19 _ q16 _
                                            (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 8 _ 9 rfl rfl) q16 _ (Tropic.spot_intro q7 q19 3 q16 9 rfl rfl) q13 _ (Tropic.spot_intro q7 q19 2 q13 9 rfl rfl)
                                            (@Tropic.Op.subRow q7 q13 q16))) _ q39 :); (Tropic.Lin.finish q7 q19 false q16 false (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q7 q19 3 q16 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 8)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))
                                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))))) q40 0
                                                                                          (@Tropic.checked q7 q19 _ 9 rfl rfl) q49 :)
                                          have q52 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 3 q16 9 rfl rfl) _ _ (Tropic.spot_intro q7 q19 2 q13 9 rfl rfl) (Classical.byContradiction q51) q49 q21
                                          have q53 := Tropic.Mag.plus _ _ _ _ q23 _ (Tropic.Mag.plus _ _ _ _ q35 _ q52)
                                          have q54 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 _ 0 _ 9 rfl rfl) _ q53 (@Tropic.checked q7 q19 _ 9 rfl rfl)
                                          have q55 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 5 (Ej 50) 9 rfl rfl) _ _ (Tropic.spot_intro q7 q19 4 q8 9 rfl rfl) (And.right (EjS_cmp 50)) (Tropic.Step.cmp_z _ _ _ _ q12) q54
                                          have q56 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) 9 rfl rfl
                                          have q57 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 4 q8 9 rfl rfl) _ _ (Tropic.spot_intro q7 q19 5 (Ej 50) 9 rfl rfl) q12 q10 _ q55 q56
                                          have q58 := Tropic.spot_intro q7 q19 7 (Scale.v (EjS 17)) 9 rfl rfl
                                          have q60 := Tropic.Lin.ofGood _ _ false q18 true _ _ (@Tropic.spot_intro q7 q19 9 _ 9 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q18 _) rfl)
                                          have q63 := Iff.refl (¬Grow (Scale.v (M z).h) (Scale.v (M z).G) 1)
                                          have q64 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.h) q18 q8) q63 (And.left (Settings.on_h ((M z).toSettings)))
                                          have q66 := fun (q59 : ¬Tropic.Cmp q7 q15 q18 (Scale.v (EjS 17))) => have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7)))
                                            (Tropic.Lin.ofSmall _ _ false _ true _ _ q58 q59) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 9))) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q19 _ q18 _
                                            (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 9 _ 9 rfl rfl) _ _ q58 q18 _ (Tropic.spot_intro q7 q19 6 q18 9 rfl rfl) (@Tropic.Op.subRow q7 q18 _))) _ q61 :);
                                            (Tropic.Lin.finish q7 q19 false q18 true (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.spot_intro q7 q19 6 q18 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 9 9)) (Tropic.Pack.spot (Nat.pow 9 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 9 9))))) q62 0 (@Tropic.checked q7 q19 _ 9 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q64) :)
                                          have q67 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q66) (Tropic.Step.cmp_z _ _ _ _ q64)
                                          have q68 := Tropic.Mag.weak _ _ _ _ _ _ q58 _ _ (Tropic.spot_intro q7 q19 4 q8 9 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q67 (@Tropic.Mag.leftMark q7 _ _ q13 (@Tropic.Mag.rootMark q7 _))
                                          have q69 := Tropic.Mag.plus _ _ _ _ q68 _ (@Tropic.Mag.weak q7 q19 _ q15 q18 _ (Tropic.spot_intro q7 q19 6 q18 9 rfl rfl) _ _ q58 (Classical.byContradiction q66) (Tropic.Step.cmp_z _ _ _ _ q64) q21)
                                          have q72 := fun (q1 : ¬q2 ≤ q4) => have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 4 q8 9 rfl rfl) _ _ (Tropic.spot_intro q7 q19 6 q18 9 rfl rfl) q1 q10 _ q69
                                            (@Tropic.checked q7 q19 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q57 q70) :)
                                          exact Classical.byContradiction q72)
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := (M z).toSettings
     let q3 := Scale.v q2.sharp
     let q4 := x + Params.ht (H z).toParams A
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Tropic.Step.one q7
     let q9 := max (q4 - y) 0
     have q11 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
     have q12 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 300000000) (Q 400000000) q8) (@Iff.refl _) (Q_gap q11)
     let q13 := Scale.v q2.h
     have q14 := Tropic.Step.cmp_link q7 q13 (Q 400000000) q8 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12)
     let q16 := Tropic.Step.cost q7 q3
     let q17 : (Tropic.Basis q7) := { base := 7, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q16) fun h => q8) (Tropic.fork q7 2 (fun h => q3) fun h => q9) }
     have q18 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q17 1 q8 7 rfl rfl)
     let q19 := Scale.v (H z).sharp
     have q20 := Tropic.Mag.ofUnit _ _ q19 _ (Tropic.Mag.negUnit _ _ _ q18)
     let q22 := Tropic.Step.two q7
     have q23 := Tropic.Mag.ofUnit _ _ q22 _ (Tropic.Mag.negUnit _ _ _ q18)
     have q24 := @Iff.mp _ (¬Tropic.Cmp q7 q13 q3 q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
     have q25 := Tropic.Step.cmp_link _ q22 _ _ (Tropic.Step.cost_lb q7 q3) (Tropic.Step.cmp_z _ _ _ _ q24)
     have q29 := Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q7 q17 2 q3 7 rfl rfl) _ _ (Tropic.spot_intro q7 q17 0 q16 7 rfl rfl) (Tropic.Step.cost_lb q7 q3) (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.rootMark q7 q22)
     have q31 := @Iff.mp _ (¬Tropic.Cmp q7 q22 q3 q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
     have q32 := Tropic.checked q7 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))))) 7 rfl rfl
     have q34 := fun (q21 : Tropic.Cmp q7 q22 q16 q8) => have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q16 7 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q8 7 rfl rfl) q21 q25 (Tropic.Mag.rootMark q7 q22) :);
       have q27 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q16 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q23 _ q26) (@Tropic.checked q7 q17 _ 7 rfl rfl) :); have q28 := (Tropic.Mag.marked q7 q17 q22 q3 (Tropic.Pack.spot
       (Nat.pow 7 0)) (Tropic.spot_intro q7 q17 0 q16 7 rfl rfl) q27 :); have q30 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q18) _ (Tropic.Mag.plus _ _ _ _ q28 _ q29) :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q17 1 q8 7 rfl rfl) _ _ (Tropic.spot_intro q7 q17 2 q3 7 rfl rfl) q31 q14 _ q30 q32 :); (Tropic.Mag.finish _ _ q33 :)
     have q35 := Tropic.Mag.weak q7 q17 q19 q22 q16 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.spot_intro q7 q17 0 q16 7 rfl rfl) q3 (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q7 q17 2 q3 7 rfl rfl) (Tropic.Step.cost_ub _ _ q34) q25
       (Tropic.Mag.twoMark q7 q19)
     have q36 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 2 q3 7 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q8 7 rfl rfl) e (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.rootMark q7 q19)
     have q37 := Tropic.Mag.plus _ _ _ _ q20 _ (Tropic.Mag.plus _ _ _ _ q35 _ q36)
     have q38 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 _ 0 _ 7 rfl rfl) _ q37 (@Tropic.checked q7 q17 _ 7 rfl rfl)
     have q40 := @Iff.mp _ (¬Tropic.Cmp q7 q19 q8 q9) (@Iff.refl _) (@Params.Pass.covers _ x y A h)
     have q41 := Tropic.checked q7 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
     have q43 := fun (q1 : ¬AlmostLE q3 q4 y) => have q10 := (fun (q5 : ¬Tropic.Cmp q7 q3 q8 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q5) :); have q15 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q10) q14 :);
       have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 1 q8 7 rfl rfl) _ _ (Tropic.spot_intro q7 q17 3 q9 7 rfl rfl) (Classical.byContradiction q10) q14 q38 :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q17 3 q9 7 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q8 7 rfl rfl) q40 q15 _ q39 q41 :); (Tropic.Mag.finish _ _ q42 :)
     exact Classical.byContradiction q43)⟩

theorem link_vx {A} (p : z.H.Pass x y A) :
    (z.link p.left).Runs (z.link p.right) (z.H.vx x y A) (z.M.vx x y A) := by
  obtain ⟨hf,ef⟩ := z.H.vx_desc p
  obtain ⟨hg,_⟩ := z.S.vx_desc (z.passM p)
  obtain ⟨hb,eb⟩ := z.M.vx_desc (z.passM p)
  rw [ef,eb]
  exact z.link_strut _ _ (z.M.table A) hf hg hb

theorem one : z.W 1 := by unfold W; (set_option backward.isDefEq.respectTransparency false in
                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                     let q4 := Tropic.Step.one q3
                                     have q5 := Tropic.spot_intro q3 ({ base := 3, env := fun h => q4 }) 0 q4 3 rfl rfl
                                     let q7 := Params.d (M z).toParams
                                     have q10 := fun (q8 : ¬Tropic.Good q3 true false q4) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q8)
                                     have q13 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 17 rfl)
                                     have q14 := @Iff.mp _ (¬Tropic.Cmp q3 (Ej 0) (Ej 17) q4) (@Iff.refl _) q13
                                     have q15 := Tropic.Step.cmp_link q3 (Scale.v (EjS 17)) (Ej 17) q4 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q14)
                                     have q16 := Tropic.Mag.zero q3 ({ base := 3, env := fun h => q4 }) (Scale.v q7)
                                     have q17 := Tropic.checked q3 ({ base := 3, env := fun h => q4 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 3 0)))) Tropic.Pack.zero) 3 rfl rfl
                                     have q19 := fun (q1 : ¬Params.Width (M z).toParams 1) => have q12 := (fun (q6 : Tropic.Cmp q3 (Scale.v q7) q4 q4) => have q11 := (@And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) (Scale.Mod q7 1)
                                       (Classical.byContradiction q10) q6 :); (q1 q11 :) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q5 _ _ q5 q12 q15 _ q16 q17 :); (Tropic.Mag.finish _ _ q18 :)
                                     exact Classical.byContradiction q19)

/-- Unit tape relay. -/
abbrev line := z.link z.one
/-- Relay at integer `ports` width. -/
abbrev box := z.link z.lit.stage

theorem link_ad (i : z.M.paddles) :
    z.line.Runs z.box (z.upper.ad i) (z.lit.ad i) :=
  z.link_strut _ _ (z.M.paddle i) (z.upper.paddle_desc i)
    ((z.marquee .mid .solo).paddle_desc i) (z.lit.paddle_desc i)

end Roost
end OAI.NumberTheory.EllipticRank.Desk
