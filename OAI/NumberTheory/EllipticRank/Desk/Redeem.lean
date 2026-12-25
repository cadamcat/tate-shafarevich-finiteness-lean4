-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Desk.Ask
public import OAI.NumberTheory.EllipticRank.Desk.Luxury
public import OAI.NumberTheory.EllipticRank.Desk.Result
public import OAI.NumberTheory.EllipticRank.Rebase.Upgrade

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] Knobs.prod Knobs.pi

namespace Roost
open FQ
variable (z : Roost) {x y : ℝˢ} {s : Slot}
attribute [local implicit_reducible] Params.ports Params.loft Params.basic Params.bigger Params.cuff
open Flux

attribute [local implicit_reducible] Span.sheets Rolling.trial
open Low OAI.NumberTheory.RankCircuits.XTR
namespace Hit
variable {z} {p : Concert} [Rooted z.M] (d : z.Hit p)

variable {r : Rolling z.M} {h : r.Sound} (o : Outcome (d.file h))
attribute [local implicit_reducible] file

lemma low_dim : (o.b.out.V 1).dim = 1 := by
  have := o.pages
  rw [o.b.out.dim_V_mass (by (set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1
                              let q2 := (KitParts.out o.b).toParams
                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                              let q5 := Tropic.Step.one q4
                              have q6 := Tropic.spot_intro q4 ({ base := 3, env := fun h => q5 }) 0 q5 3 rfl rfl
                              let q8 := Params.d q2
                              have q11 := fun (q9 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q9)
                              let q15 := Slack 600000000
                              have q17 := fun (q14 : Tropic.Good q4 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q4 true true q15) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q15) (@And.left _ _ (@Slack_growth _))
                                (Tropic.Step.of_zero q4 q15 true q14)
                              have q18 := Tropic.Step.cmp_link q4 (Scale.v q2.G) q15 q5 (@And.right _ _ (@SlackS_cmp _)) q17
                              have q19 := Tropic.Mag.zero q4 ({ base := 3, env := fun h => q5 }) (Scale.v q8)
                              have q20 := Tropic.checked q4 ({ base := 3, env := fun h => q5 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 3 0)))) Tropic.Pack.zero) 3 rfl rfl
                              have q22 := fun (q1 : ¬Params.Width q2 1) => have q13 := (fun (q7 : Tropic.Cmp q4 (Scale.v q8) q5 q5) => have q12 := (@And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) (Scale.Mod q8 1)
                                (Classical.byContradiction q11) q7 :); (q1 q12 :) :); have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q6 q13 q18 _ q19 q20 :); (Tropic.Mag.finish _ _ q21 :)
                              exact Classical.byContradiction q22)),Scale.res_one,o.render.one,mul_one]

/-- Rendered emits restricted to final unit tape. -/
abbrev cut (i : d.t.N) := o.b.out.restrict (o.menu i) 1

lemma legal_cut : Legal (d.cut o) := by
  unfold cut
  exact fun I =>
          plot_fun fun J r_1 x a =>
            Plot.app
              (Plot.app (Sheets.legal_restrict (KitParts.out o.b).toSheets J)
                (Plot.app (o.legal_menu J) ‹Plot x›))
              (legal_auto 1 J)

lemma matches_cut (i : d.t.N) :
    (o.render.V 1).Matches (d.seat (d.t.emit d.x i)) (d.cut o i) :=
  o.menu_matches i 1

lemma ratio {U : d.room.obj.Sub} {u}
    (e : (o.render.V 1).Matches (d.seat U) u) :
    Carry (U.dim / d.room.obj.dim) u.dim := by
  apply Carry.transit d.scope.le
    ((d.seat_dim U).div d.amountCarry (ne_of_gt d.mint.pos))
  have v := e.dim
  unfold Tune.Span at v
  rw [o.render.unit] at v
  exact v

private lemma flip {v x y : ℝˢ} (h : x =ₐ[v] y) : y =ₐ[v] x := by (set_option backward.isDefEq.respectTransparency false in
                                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                   have q5 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => x - y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => y - x)
                                                                     (Tropic.fork q4 3 (fun h => x) fun h => y)) }) 2 (y - x) 9 rfl rfl
                                                                   have q6 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => x - y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => y - x)
                                                                     (Tropic.fork q4 3 (fun h => x) fun h => y)) }) 3 x 9 rfl rfl
                                                                   have q7 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => x - y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => y - x)
                                                                     (Tropic.fork q4 3 (fun h => x) fun h => y)) }) 4 y 9 rfl rfl
                                                                   have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q4 y x)
                                                                   have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 0 _ 9 rfl rfl) y _ q7 x _ q6 (@Tropic.Op.subRow q4 x y))
                                                                   have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                                                                   have q11 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => x - y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => y - x)
                                                                     (Tropic.fork q4 3 (fun h => x) fun h => y)) }) 0 (x - y) 9 rfl rfl
                                                                   have q15 := @Iff.mp _ (¬Tropic.Cmp q4 v (Tropic.Step.one q4) (x - y)) (Iff.refl (¬Grow v 1 (x - y))) h
                                                                   have q20 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => x - y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => y - x)
                                                                     (Tropic.fork q4 3 (fun h => x) fun h => y)) }) 1 (Tropic.Step.one q4) 9 rfl rfl
                                                                   have q22 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => x - y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => y - x)
                                                                     (Tropic.fork q4 3 (fun h => x) fun h => y)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))))) 9 rfl rfl
                                                                   have q24 := fun (q1 : ¬AlmostEq v y x) => have q14 := (fun (q13 : ¬Tropic.Cmp q4 v (Tropic.Step.one q4) (y - x)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q13) :);
                                                                     have q16 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14) (Tropic.Step.cmp_z _ _ _ _ q15) :); have q18 := (fun (q2 : ¬Tropic.Cmp q4 (Tropic.Step.two q4)
                                                                     (y - x) (x - y)) => have q12 := (Tropic.Lin.plus q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => x - y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2
                                                                     (fun h => y - x) (Tropic.fork q4 3 (fun h => x) fun h => y)) }) false (y - x) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))))) (Tropic.Lin.ofZero _ _ false (y - x) _ q10)
                                                                     (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q2) :); (Tropic.Lin.finish q4
                                                                     ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => x - y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => y - x) (Tropic.fork q4 3 (fun h => x)
                                                                     fun h => y)) }) false (y - x) true (Tropic.Pack.spot (Nat.pow 9 2)) (@Tropic.spot_intro q4 _ 2 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))))
                                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 9 3)))))) (Tropic.Pack.spot (Nat.pow 9 0))) q12 0 (@Tropic.checked q4 _ _ 9 rfl rfl) q16 :) :); have q19 := (Tropic.Step.cmp_link _ _ _ _
                                                                     (Classical.byContradiction q18) q16 :); have q21 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ v v _ _ q20 _ _ q5 (Classical.byContradiction q14)
                                                                     (Tropic.Step.cmp_z _ _ _ _ q15) (@Tropic.Mag.rootMark q4 v)) _ (@Tropic.Mag.weak q4 _ v _ _ _ q5 _ _ q11 (Classical.byContradiction q18) q16
                                                                     (@Tropic.Mag.twoMark q4 v)) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q20 q15 q19 _ q21 q22 :); (Tropic.Mag.finish _ _ q23 :)
                                                                   exact Classical.byContradiction q24)

/-- These cuts receive the template emissions with the required meet length control. -/
lemma forwards : Forwards (d.t.emit d.x) (d.cut o) where
  bot {i} e := (d.matches_cut o i).eq (o.render.V 1).bot (by rw [e,d.seat_bot])
  top {i} e := (d.matches_cut o i).eq (o.render.V 1).top (by rw [e,d.seat_top])
  mono e := (d.matches_cut o _).le (d.matches_cut o _) (d.seat_mono e)
  dim i j := by
    rw [d.low_dim,div_one]
    apply flip
    refine d.ratio o ?_
    rw [d.seat_inf]
    exact (d.matches_cut o i).inf (d.matches_cut o j)

/-- Mesh prices survive rendering; upgrade completes station prices. -/
lemma price : PricePage o.b.out :=
  haveI := o.pages
  o.b.out.upgrade rfl rfl rfl o.render.one z.sheet z.net
    (o.meshSale _ (d.meshSale h) rfl)

variable (ok : ∀ p, Anchorage (o.factory p))

/-- Package a station at prescribed parameters. -/
abbrev dock : Dock z.finish :=
  ⟨⟨o.b.engine,o.b.paper,o.b.ink⟩,o.pages,o.render.one,o.discount,d.price o,ok _,o.grid⟩

/-- Applying readability yields certificate, with good extensions by menu. -/
lemma album : Nonempty (Album (d.dock o ok).station p) := by
  obtain ⟨b,s,hs,e⟩ := d.reads d.x d.legal d.size d.cheap (d.cut o) (d.legal_cut o)
    (d.low_dim o) (d.forwards o)
  refine ⟨⟨b,fun v l a => o.menu (s v l a),?_,fun _ _ _ => o.good _ (d.good_menu h _),e⟩⟩
  exact fun I =>
          plot_fun fun J r_1 x a =>
            plot_fun fun J_1 r_2 x_1 a =>
              plot_fun fun J_2 r_3 x_2 a =>
                Plot.app (o.legal_menu J_2)
                  (Plot.app
                    (Plot.app
                      (Plot.app (hs J_2)
                        (Plot.app (Plot.asLegal ‹Plot x› J_2)
                          (Plot.app (legal_ieval_const r_2 J_2)
                            (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))))
                      (Plot.app (Plot.asLegal ‹Plot x_1› J_2)
                        (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))
                    ‹Plot x_2›)

lemma history (scan : r.SoundScan) (g : Gauges z.M) :
    History (d.dock o ok).station.toTrial :=
  ⟨z.M,inferInstance,r,d.b,d.scope,o.b,o.render,o.pages,rfl,g,scan,z.lane_bound,z.sound.test_L⟩

include d in
/-- A hit, rendering contract, sound rebasing and gauges suffice for station with album and
history. -/
lemma redeemed (lux : Luxury) (h : r.Sound) (scan : r.SoundScan) (g : Gauges z.M) :
    ∃ a : Dock z.finish, Nonempty (Album a.station p) ∧ History a.station.toTrial := by
  have pocket : d.scope.L.Pocket := (inferInstanceAs Igneous.Camp.main.G.Pocket)
  obtain ⟨b,k⟩ := lux (d.file h) pocket
  exact ⟨d.dock b k,d.album b k,d.history b k scan g⟩

end Hit
end Roost
end OAI.NumberTheory.EllipticRank.Desk
