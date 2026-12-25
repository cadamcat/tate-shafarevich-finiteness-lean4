-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.IPC.Match

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

namespace Trio
variable {K I : Shape P.g} {a b : Bundle P.W (K.prod I)}
    {k : Bundle P.W K} {i : Bundle P.W I}
    {A : D.Arm a} {J : Trio A b k i} {T : D.Stage}

namespace Runs
variable (h : J.Runs T)
include h

private lemma x_zero {U : Exact E.Ω} (l : T.base J.ub.box ≤ U) (y : tap A.y ≤ U) :
    tap J.X ≤ U :=
  Test.tap_sub (tap_zip (tap_left (h.src_side.trans l)) y)
    (tap_zip (h.ks.trans l) (h.iside.trans l))

private lemma right_bid :
    (A.cut.foyer T).Bid none
      (T.base J.ub.box + tap A.f.sym + tap A.p.sym + tap A.y + tap J.X +
        tap J.minor (-1) + tap J.cable (-1))
      (- wr b + we b + P.s.dust) := by
  have r := h.boot (J.ub.slide_good b h.g.toSafe h.bu (-1)) 0 0
  have p := J.ub.slide_price b h.g h.bu (d := -1) (by norm_num)
  change (A.cut.foyer T).Bid none
    (T.base J.ub.box + tap J.B (-1) + tap A.f.sym + tap A.p.sym) _ at r
  rw [zero_mul,zero_mul,add_zero,add_zero] at r
  rw [neg_one_mul] at p

  have j := Live.at_depth (h.live_y (A.cut.foyer T)) 0
  rw [Test.add_stamp,show (tap A.img).stamp 0 = tap A.img by simp,
    show (tap A.f.sym).stamp 0 = tap A.f.sym by simp] at j
  have r := (r.mono p).free j
    (Test.both ((tap_right h.src_side).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                  have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (Stage.base T (Draw.box J.ub))
                                                  have q2 := Test.subleft (tap (Seat.sym A.f)) (Test.subleft (tap (B J) (-1)) q1)
                                                  exact Test.subleft (tap (Seat.sym A.p)) q2))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                     have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.f))
                                                                                                     have q2 := Test.subright (Stage.base T (Draw.box J.ub) + tap (B J) (-1)) q1
                                                                                                     exact Test.subleft (tap (Seat.sym A.p)) q2)))

  have u := h.send h.typeF (-1) 0 le_rfl
  rw [sub_zero,zero_mul,abs_neg,abs_one,add_zero,one_mul] at u
  change (A.cut.foyer T).May (tap J.Y (-1)) _ _ at u

  have r := r.use u (Test.both (tap_right (a := J.B) (by (set_option backward.isDefEq.respectTransparency false in
                                                          have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (B J) (-1))
                                                          have q2 := Test.subleft (tap (Seat.sym A.f)) (Test.subright (Stage.base T (Draw.box J.ub)) q1)
                                                          exact Test.subleft (tap (Arm.y A)) (Test.subleft (tap (Seat.sym A.p)) q2)))) (by 
                                                                    (set_option backward.isDefEq.respectTransparency false in
                                                                     have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.f))
                                                                     have q2 := Test.subright (Stage.base T (Draw.box J.ub) + tap (B J) (-1)) q1
                                                                     exact Test.subleft (tap (Arm.y A)) (Test.subleft (tap (Seat.sym A.p)) q2))))
  exact r.down (Test.both (Test.both (Test.both (by (set_option backward.isDefEq.respectTransparency false in
                                                     have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (Stage.base T (Draw.box J.ub))
                                                     have q2 := Test.subleft (tap (Seat.sym A.f)) (Test.subleft (tap (B J) (-1)) q1)
                                                     have q3 := Test.subleft (tap (Arm.y A)) (Test.subleft (tap (Seat.sym A.p)) q2)
                                                     let q4 := tap (Y J) (-1)
                                                     have q5 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.f))
                                                     have q6 := Test.subright (Stage.base T (Draw.box J.ub) + tap (B J) (-1)) q5
                                                     have q7 := Test.subleft (tap (Arm.y A)) (Test.subleft (tap (Seat.sym A.p)) q6)
                                                     have q8 := Test.both (Test.subleft q4 q3) (Test.subleft q4 q7)
                                                     have q9 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.p))
                                                     have q10 := Test.subright (Stage.base T (Draw.box J.ub) + tap (B J) (-1) + tap (Seat.sym A.f)) q9
                                                     have q11 := Test.subleft q4 (Test.subleft (tap (Arm.y A)) q10)
                                                     exact Test.both (Test.both q8 q11) (@Test.subleft _ _ _ _ q4 (@Test.subright _ _ _ _ _ (@le_refl _ _ _))))) (
                                                           h.x_zero (by (set_option backward.isDefEq.respectTransparency false in
                                                                         have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (Stage.base T (Draw.box J.ub))
                                                                         have q2 := Test.subleft (tap (Seat.sym A.f)) (Test.subleft (tap (B J) (-1)) q1)
                                                                         have q3 := Test.subleft (tap (Arm.y A)) (Test.subleft (tap (Seat.sym A.p)) q2)
                                                                         exact Test.subleft (tap (Y J) (-1)) q3)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                       have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Arm.y A))
                                                                                                                       have q2 := Test.subright (Stage.base T (Draw.box J.ub) + tap (B J) (-1) + tap (Seat.sym A.f) + tap (Seat.sym A.p)) q1
                                                                                                                       exact Test.subleft (tap (Y J) (-1)) q2))))
    (Test.tap_sub (by (set_option backward.isDefEq.respectTransparency false in
                       have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (B J) (-1))
                       have q2 := Test.subleft (tap (Seat.sym A.f)) (Test.subright (Stage.base T (Draw.box J.ub)) q1)
                       have q3 := Test.subleft (tap (Arm.y A)) (Test.subleft (tap (Seat.sym A.p)) q2)
                       exact Test.subleft (tap (Y J) (-1)) q3)) (tap_zip ((Test.subtap h.ks (by norm_num)).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                      have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (Stage.base T (Draw.box J.ub))
                                                                                                                      have q2 := Test.subleft (tap (Seat.sym A.f)) (Test.subleft (tap (B J) (-1)) q1)
                                                                                                                      have q3 := Test.subleft (tap (Arm.y A)) (Test.subleft (tap (Seat.sym A.p)) q2)
                                                                                                                      exact Test.subleft (tap (Y J) (-1)) q3)))
      tap_zero)))
    (Test.tap_sub ((Test.subtap h.iside (by norm_num)).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                  have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (Stage.base T (Draw.box J.ub))
                                                                  have q2 := Test.subleft (tap (Seat.sym A.f)) (Test.subleft (tap (B J) (-1)) q1)
                                                                  have q3 := Test.subleft (tap (Arm.y A)) (Test.subleft (tap (Seat.sym A.p)) q2)
                                                                  exact Test.subleft (tap (Y J) (-1)) q3))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                 have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Y J) (-1))
                                                                                                                 exact Test.subright (Stage.base T (Draw.box J.ub) + tap (B J) (-1) + tap (Seat.sym A.f) + tap (Seat.sym A.p) + tap
                                                                                                                   (Arm.y A)) q1))))

lemma recoup :
    (A.cut.foyer T).Bid none
      (T.foot + tap A.f.sym (Arm.m D) + tap A.p.sym + tap A.y + tap J.X 1 + tap J.Y)
      (J.bid T + (- wr b + we b + P.s.dust)) := by
  apply h.match_bid.stitch h.right_bid
  refine Test.Stitch.down (T := T.base J.ub.box + tap A.f.sym (Arm.m D) + tap A.p.sym +
    tap A.y + tap J.X 1 + tap J.minor + tap J.cable) ?_ ?_
  · refine .add (.add (.add (.add (.add (.add
      (.retain_plain ((T.base_le _).trans (by (set_option backward.isDefEq.respectTransparency false in
                                               have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (Stage.foot T)
                                               have q2 := Test.subleft (tap (Seat.sym A.p)) (Test.subleft (tap (Seat.sym A.f) (Arm.m D)) q1)
                                               have q3 := Test.subleft (tap (X J) 1) (Test.subleft (tap (Arm.y A)) q2)
                                               exact Test.subleft (tap (cable J) 1) (Test.subleft (tap (minor J) 1) q3)))) (by
                                                         rw [T.base_stamp]; (set_option backward.isDefEq.respectTransparency false in
                                                                             have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (Stage.base T (Draw.box J.ub))
                                                                             have q2 := Test.subleft (tap (Seat.sym A.p)) (Test.subleft (tap (Seat.sym A.f)) q1)
                                                                             have q3 := Test.subleft (tap (X J)) (Test.subleft (tap (Arm.y A)) q2)
                                                                             exact Test.subleft (tap (cable J) (-1)) (Test.subleft (tap (minor J) (-1)) q3))))
      ?_) ?_) ?_) ?_) ?_) ?_
    all_goals (first
               | (suffices q0 : Arm.m D ≤ Arm.m D + 0 from (by
                     set_option backward.isDefEq.respectTransparency false in
                     have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.f) (Arm.m D))
                     have q2 := Test.subleft (tap (Seat.sym A.p)) (Test.subright (Stage.foot T) q1)
                     have q3 := Test.subleft (tap (X J) 1) (Test.subleft (tap (Arm.y A)) q2)
                     have q4 := Test.subleft (tap (cable J) 1) (Test.subleft (tap (minor J) 1) q3)
                     have q5 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.f))
                     have q6 := Test.subleft (tap (Seat.sym A.p)) (Test.subright (Stage.base T (Draw.box J.ub)) q5)
                     have q7 := Test.subleft (tap (X J)) (Test.subleft (tap (Arm.y A)) q6)
                     have q8 := Test.subleft (tap (cable J) (-1)) (Test.subleft (tap (minor J) (-1)) q7)
                     exact Test.Stitch.tap _ _ q4 q8 q0))
               | (suffices q0 : @LE.le ℝ _ 0 (0 + 0) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.p))
                     have q2 := Test.subright (Stage.foot T + tap (Seat.sym A.f) (Arm.m D)) q1
                     have q3 := Test.subleft (tap (X J) 1) (Test.subleft (tap (Arm.y A)) q2)
                     have q4 := Test.subleft (tap (cable J) 1) (Test.subleft (tap (minor J) 1) q3)
                     have q5 := Test.subright (Stage.base T (Draw.box J.ub) + tap (Seat.sym A.f)) q1
                     have q6 := Test.subleft (tap (X J)) (Test.subleft (tap (Arm.y A)) q5)
                     have q7 := Test.subleft (tap (cable J) (-1)) (Test.subleft (tap (minor J) (-1)) q6)
                     exact Test.Stitch.tap _ _ q4 q7 q0))
               | (suffices q0 : @LE.le ℝ _ 0 (0 + 0) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Arm.y A))
                     have q2 := Test.subright (Stage.foot T + tap (Seat.sym A.f) (Arm.m D) + tap (Seat.sym A.p)) q1
                     have q3 := Test.subleft (tap (minor J) 1) (Test.subleft (tap (X J) 1) q2)
                     have q4 := Test.subright (Stage.base T (Draw.box J.ub) + tap (Seat.sym A.f) + tap (Seat.sym A.p)) q1
                     have q5 := Test.subleft (tap (minor J) (-1)) (Test.subleft (tap (X J)) q4)
                     exact Test.Stitch.tap _ _ (Test.subleft (tap (cable J) 1) q3) (Test.subleft (tap (cable J) (-1)) q5) q0))
               | (suffices q0 : @LE.le ℝ _ 1 (1 + 0) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (X J) 1)
                     have q2 := Test.subright (Stage.foot T + tap (Seat.sym A.f) (Arm.m D) + tap (Seat.sym A.p) + tap (Arm.y A)) q1
                     have q3 := Test.subleft (tap (cable J) 1) (Test.subleft (tap (minor J) 1) q2)
                     have q4 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (X J))
                     have q5 := Test.subright (Stage.base T (Draw.box J.ub) + tap (Seat.sym A.f) + tap (Seat.sym A.p) + tap (Arm.y A)) q4
                     have q6 := Test.subleft (tap (cable J) (-1)) (Test.subleft (tap (minor J) (-1)) q5)
                     exact Test.Stitch.tap _ _ q3 q6 q0))
               | (suffices q0 : @LE.le ℝ _ 0 (1 + -1) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (minor J) 1)
                     have q2 := Test.subright (Stage.foot T + tap (Seat.sym A.f) (Arm.m D) + tap (Seat.sym A.p) + tap (Arm.y A) + tap (X J) 1) q1
                     have q3 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (minor J) (-1))
                     have q4 := Test.subright (Stage.base T (Draw.box J.ub) + tap (Seat.sym A.f) + tap (Seat.sym A.p) + tap (Arm.y A) + tap (X J)) q3
                     exact Test.Stitch.tap _ _ (Test.subleft (tap (cable J) 1) q2) (Test.subleft (tap (cable J) (-1)) q4) q0))
               | (suffices q0 : @LE.le ℝ _ 0 (1 + -1) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (cable J) 1)
                     have q2 := Test.subright (Stage.foot T + tap (Seat.sym A.f) (Arm.m D) + tap (Seat.sym A.p) + tap (Arm.y A) + tap (X J) 1 + tap (minor J) 1) q1
                     have q3 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (cable J) (-1))
                     have q4 := Test.subright (Stage.base T (Draw.box J.ub) + tap (Seat.sym A.f) + tap (Seat.sym A.p) + tap (Arm.y A) + tap (X J) + tap (minor J) (-1)) q3
                     exact Test.Stitch.tap _ _ q2 q4 q0))); linarith only
  · refine Test.both (Test.both (Test.both (Test.both (Test.both ?_ (by (set_option backward.isDefEq.respectTransparency false in
                                                                         have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.f) (Arm.m D))
                                                                         have q2 := Test.subleft (tap (Seat.sym A.p)) (Test.subright (Stage.base T (Draw.box J.ub)) q1)
                                                                         have q3 := Test.subleft (tap (X J) 1) (Test.subleft (tap (Arm.y A)) q2)
                                                                         exact Test.subleft (tap (cable J)) (Test.subleft (tap (minor J)) q3)))) (by 
                                                                                   (set_option backward.isDefEq.respectTransparency false in
                                                                                    have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.p))
                                                                                    have q2 := Test.subright (Stage.base T (Draw.box J.ub) + tap (Seat.sym A.f) (Arm.m D)) q1
                                                                                    have q3 := Test.subleft (tap (X J) 1) (Test.subleft (tap (Arm.y A)) q2)
                                                                                    exact Test.subleft (tap (cable J)) (Test.subleft (tap (minor J)) q3))))
      (by (set_option backward.isDefEq.respectTransparency false in
           have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Arm.y A))
           have q2 := Test.subright (Stage.base T (Draw.box J.ub) + tap (Seat.sym A.f) (Arm.m D) + tap (Seat.sym A.p)) q1
           have q3 := Test.subleft (tap (minor J)) (Test.subleft (tap (X J) 1) q2)
           exact Test.subleft (tap (cable J)) q3))) (by (set_option backward.isDefEq.respectTransparency false in
                                                         have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (X J) 1)
                                                         have q2 := Test.subright (Stage.base T (Draw.box J.ub) + tap (Seat.sym A.f) (Arm.m D) + tap (Seat.sym A.p) + tap (Arm.y A)) q1
                                                         exact Test.subleft (tap (cable J)) (Test.subleft (tap (minor J)) q2))))
      (J.cable_Y Test.snd_le (h.iside.trans (by (set_option backward.isDefEq.respectTransparency false in
                                                 have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (Stage.base T (Draw.box J.ub))
                                                 have q2 := Test.subleft (tap (Seat.sym A.p)) (Test.subleft (tap (Seat.sym A.f) (Arm.m D)) q1)
                                                 have q3 := Test.subleft (tap (X J) 1) (Test.subleft (tap (Arm.y A)) q2)
                                                 exact Test.subleft (tap (cable J)) (Test.subleft (tap (minor J)) q3)))))
    exact (J.ub.reset b h.bu).trans (Test.both (by (set_option backward.isDefEq.respectTransparency false in
                                                    have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (Stage.base T (Draw.box J.ub))
                                                    have q2 := Test.subleft (tap (Seat.sym A.p)) (Test.subleft (tap (Seat.sym A.f) (Arm.m D)) q1)
                                                    have q3 := Test.subleft (tap (X J) 1) (Test.subleft (tap (Arm.y A)) q2)
                                                    exact Test.subleft (tap (cable J)) (Test.subleft (tap (minor J)) q3)))
      (J.minor_B (by (set_option backward.isDefEq.respectTransparency false in
                      have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (minor J))
                      have q2 := Test.subright (Stage.base T (Draw.box J.ub) + tap (Seat.sym A.f) (Arm.m D) + tap (Seat.sym A.p) + tap (Arm.y A) + tap (X J) 1) q1
                      exact Test.subleft (tap (cable J)) q2)) (h.ks.trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                               have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (Stage.base T (Draw.box J.ub))
                                                                               have q2 := Test.subleft (tap (Seat.sym A.p)) (Test.subleft (tap (Seat.sym A.f) (Arm.m D)) q1)
                                                                               have q3 := Test.subleft (tap (X J) 1) (Test.subleft (tap (Arm.y A)) q2)
                                                                               exact Test.subleft (tap (cable J)) (Test.subleft (tap (minor J)) q3))))))

end Runs
end Trio
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
