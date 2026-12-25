-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.IPC.Trio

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

private lemma color_shift :
    (A.cut.foyer T).May (tap J.color 1) (tap J.delta 1 + tap A.f.sym) P.s.dust := by
  have u := h.send (h.R.typed_sub h.type_img h.typeF) 1 0 le_rfl
  rw [sub_zero,zero_mul,abs_one,add_zero,one_mul] at u
  exact ((h.R.T_sub A.f h.type_img h.typeF).symm.tap u).up
    (add_le_add (tap_right (a := J.delta) le_rfl) le_rfl)

lemma add_difference {U v}
    (t : Tab (A.cut.foyer T) (A.deck T) U v)
    (e : tap J.delta ≤ U) (c : tap J.color ≤ U) :
    Tab (A.cut.foyer T) (A.deck T) (U + tap J.delta 1 + tap J.color 1)
      (v + (J.deltaQ T + P.s.dust)) := by
  have l : T.τ.Live T.foot J.delta := .le h.delta0
  have q := h.good.H_bid (h.promote l)
  rw [h.H l,Arm.Loaded.deck_stamp] at q
  have q' := q.use h.color_shift (Test.both Test.snd_le (by unfold Arm.deck; (set_option backward.isDefEq.respectTransparency false in
                                                                              have qq1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.f))
                                                                              have qq2 := Test.subleft (tap (Seat.sym A.p)) (Test.subright (Stage.foot T) qq1)
                                                                              exact Test.subleft (tap (delta J) 1) qq2)))
  rw [add_assoc]
  refine t.grow q' (by rw [Arm.Loaded.deck_stamp]; (set_option backward.isDefEq.respectTransparency false in
                                                    have qq1 := @le_refl (Exact (Ω E)) Test.instPreorder (Arm.deck A T)
                                                    exact Test.subleft (tap (color J) 1) (Test.subleft (tap (delta J) 1) qq1))) (.add ?_ ?_)
    (.add (Live.tap (h.promote l) _) (Live.tap h.liveColor _))
  · exact .tap 0 1 e (by (set_option backward.isDefEq.respectTransparency false in
                          have qq1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (delta J) 1)
                          exact Test.subleft (tap (color J) 1) (Test.subright (Arm.deck A T) qq1))) (by simp)
  · exact .tap 0 1 c Test.snd_le (by simp)

private lemma start :
    Tab (A.cut.foyer T) (A.deck T)
      (T.foot + tap A.f.sym (Arm.m D) + tap A.p.sym + tap A.y)
      (A.spark T + Arm.m D * E.rate D.machine.fuel + 2*P.s.dust) := by

  have u := h.send h.type_img 1 1 zero_le_one
  rw [sub_self,abs_one,one_mul,one_add_one_eq_two] at u
  have i := h.boot (h.fire 1) (Arm.m D) 0
  rw [zero_mul,add_zero,h.spark] at i
  exact ⟨h.good,(i.use u (by (set_option backward.isDefEq.respectTransparency false in
                              have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Arm.img A) 1)
                              have q2 := Test.subleft (tap (Seat.sym A.f) (Arm.m D)) (Test.subright (Stage.foot T) q1)
                              exact Test.both (Test.subleft (tap (Seat.sym A.p)) q2) (@Test.subleft _ _ _ _ _ (@Test.subright _ _ _ _ _ (@le_refl _ _ _)))))).down (by
                                             change _ ≤ _ + tap A.y; (set_option backward.isDefEq.respectTransparency false in
                                                                      have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (Stage.foot T)
                                                                      have q2 := Test.subleft (tap (Seat.sym A.f) (Arm.m D)) (Test.subleft (tap (Arm.img A) 1) q1)
                                                                      have q3 := Test.subleft (tap (Arm.y A)) (Test.subleft (tap (Seat.sym A.p)) q2)
                                                                      have q4 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.f) (Arm.m D))
                                                                      have q5 := Test.subright (Stage.foot T + tap (Arm.img A) 1) q4
                                                                      have q6 := Test.subleft (tap (Arm.y A)) (Test.subleft (tap (Seat.sym A.p)) q5)
                                                                      have q7 := Test.both (Test.both q3 q6) (@Test.subleft _ _ _ _ _ (@Test.subright _ _ _ _ _ (@le_refl _ _ _)))
                                                                      exact Test.both q7 (@Test.subright _ _ _ _ _ (@le_refl _ _ _)))),
    .add (.blind (by simp [Arm.deck])) h.y⟩

lemma match_bid :
    (A.cut.foyer T).Bid none
      (T.foot + tap A.f.sym (Arm.m D) + tap A.p.sym + tap A.y + tap J.X 1 +
        tap J.minor 1 + tap J.cable 1)
      (J.bid T) := by
  have l : T.τ.Live T.foot J.minor := .le h.minor0
  have t := h.start.extendOne (h.promote l) (h.minor0.trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                 have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (Stage.foot T)
                                                                 have q2 := Test.subleft (tap (Seat.sym A.p)) (Test.subleft (tap (Seat.sym A.f) (Arm.m D)) q1)
                                                                 exact Test.subleft (tap (Arm.y A)) q2)))
  rw [h.H l,← minorQ] at t
  have u := h.send h.typeF 1 1 zero_le_one
  rw [sub_self,abs_one,one_mul,one_add_one_eq_two] at u
  change (A.cut.foyer T).May (tap J.Y) _ _ at u
  have t := t.append u (Test.both (J.minor_F Test.snd_le) (by (set_option backward.isDefEq.respectTransparency false in
                                                               have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.f) (Arm.m D))
                                                               have q2 := Test.subleft (tap (Seat.sym A.p)) (Test.subright (Stage.foot T) q1)
                                                               exact Test.subleft (tap (minor J) 1) (Test.subleft (tap (Arm.y A)) q2)))) h.liveY
  have t := t.extendOne h.liveCable (Test.tap_sub (h.i0.trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                   have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (Stage.foot T)
                                                                   have q2 := Test.subleft (tap (Seat.sym A.p)) (Test.subleft (tap (Seat.sym A.f) (Arm.m D)) q1)
                                                                   have q3 := Test.subleft (tap (minor J) 1) (Test.subleft (tap (Arm.y A)) q2)
                                                                   exact Test.subleft (tap (Y J)) q3))) Test.snd_le)
  rw [h.cableH] at t
  have t := h.add_difference t (h.delta0.trans (by (set_option backward.isDefEq.respectTransparency false in
                                                    have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (Stage.foot T)
                                                    have q2 := Test.subleft (tap (Seat.sym A.p)) (Test.subleft (tap (Seat.sym A.f) (Arm.m D)) q1)
                                                    have q3 := Test.subleft (tap (minor J) 1) (Test.subleft (tap (Arm.y A)) q2)
                                                    exact Test.subleft (tap (cable J) 1) (Test.subleft (tap (Y J)) q3)))) (
                                                           Test.tap_sub (by (set_option backward.isDefEq.respectTransparency false in
                                                                             have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Arm.y A))
                                                                             have q2 := Test.subright (Stage.foot T + tap (Seat.sym A.f) (Arm.m D) + tap (Seat.sym A.p)) q1
                                                                             have q3 := Test.subleft (tap (Y J)) (Test.subleft (tap (minor J) 1) q2)
                                                                             exact Test.subleft (tap (cable J) 1) q3)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                            have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Y J))
                                                                                                                            have q2 := Test.subright (Stage.foot T + tap (Seat.sym A.f) (Arm.m D) + tap (Seat.sym A.p) + tap (Arm.y A) + tap
                                                                                                                              (minor J) 1) q1
                                                                                                                            exact Test.subleft (tap (cable J) 1) q2)))
  refine (t.bid.down ?_).mono (by unfold bid; linarith only)
  exact Test.both (Test.both (Test.both (by (set_option backward.isDefEq.respectTransparency false in
                                             have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (Stage.foot T + tap (Seat.sym A.f) (Arm.m D) + tap (Seat.sym A.p) + tap (Arm.y A))
                                             have q2 := Test.subleft (tap (Y J)) (Test.subleft (tap (minor J) 1) q1)
                                             have q3 := Test.subleft (tap (delta J) 1) (Test.subleft (tap (cable J) 1) q2)
                                             exact Test.subleft (tap (color J) 1) q3))
    (J.build (by (set_option backward.isDefEq.respectTransparency false in
                  have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (minor J) 1)
                  have q2 := Test.subright (Stage.foot T + tap (Seat.sym A.f) (Arm.m D) + tap (Seat.sym A.p) + tap (Arm.y A)) q1
                  have q3 := Test.subleft (tap (cable J) 1) (Test.subleft (tap (Y J)) q2)
                  exact Test.subleft (tap (color J) 1) (Test.subleft (tap (delta J) 1) q3))) (by 
                           (set_option backward.isDefEq.respectTransparency false in
                            have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (cable J) 1)
                            have q2 := Test.subright (Stage.foot T + tap (Seat.sym A.f) (Arm.m D) + tap (Seat.sym A.p) + tap (Arm.y A) + tap (minor J) 1 + tap (Y J)) q1
                            exact Test.subleft (tap (color J) 1) (Test.subleft (tap (delta J) 1) q2))) (by 
                                     (set_option backward.isDefEq.respectTransparency false in
                                      have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (delta J) 1)
                                      have q2 := Test.subright (Stage.foot T + tap (Seat.sym A.f) (Arm.m D) + tap (Seat.sym A.p) + tap (Arm.y A) + tap (minor J) 1 + tap (Y J) + tap (cable J) 1) q1
                                      exact Test.subleft (tap (color J) 1) q2)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                     have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (color J) 1)
                                                                                     exact Test.subright (Stage.foot T + tap (Seat.sym A.f) (Arm.m D) + tap (Seat.sym A.p) + tap (Arm.y A) + tap (minor J) 1 + tap (Y J) + tap (cable J) 1 + tap
                                                                                       (delta J) 1) q1)))) (by 
                                                           (set_option backward.isDefEq.respectTransparency false in
                                                            have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (minor J) 1)
                                                            have q2 := Test.subright (Stage.foot T + tap (Seat.sym A.f) (Arm.m D) + tap (Seat.sym A.p) + tap (Arm.y A)) q1
                                                            have q3 := Test.subleft (tap (cable J) 1) (Test.subleft (tap (Y J)) q2)
                                                            exact Test.subleft (tap (color J) 1) (Test.subleft (tap (delta J) 1) q3)))) (by 
                                                                      (set_option backward.isDefEq.respectTransparency false in
                                                                       have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (cable J) 1)
                                                                       have q2 := Test.subright (Stage.foot T + tap (Seat.sym A.f) (Arm.m D) + tap (Seat.sym A.p) + tap (Arm.y A) + tap (minor J) 1 + tap (Y J)) q1
                                                                       exact Test.subleft (tap (color J) 1) (Test.subleft (tap (delta J) 1) q2)))

end Runs
end Trio
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
