-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.IPC.Recoup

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

lemma hybrid :
    (A.cut.foyer T).Bid none
      (A.cut.tape T + tap J.X 1 + tap J.F 1)
      (A.spark T + Arm.dues D I + J.minorQ T + J.cableQ T + J.deltaQ T -
        wr b + we b + 10*P.s.dust) := by
  let G := T.foot + tap A.y + tap J.X 1
  have l : (A.cut.foyer T).Bid none
      (G + tap J.F + tap A.f.sym (Arm.m D) + tap J.Y (1 + -1) + tap A.p.sym)
      (J.bid T + (- wr b + we b + P.s.dust)) := by
    rw [add_neg_cancel]
    unfold G
    exact h.recoup.down (Test.both (Test.both (Test.both (Test.both (by (set_option backward.isDefEq.respectTransparency false in
                                                                         have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (Stage.foot T)
                                                                         have q2 := Test.subleft (tap (Seat.sym A.p)) (Test.subleft (tap (Seat.sym A.f) (Arm.m D)) q1)
                                                                         have q3 := Test.subleft (tap (X J) 1) (Test.subleft (tap (Arm.y A)) q2)
                                                                         have q4 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Arm.y A))
                                                                         have q5 := Test.subright (Stage.foot T + tap (Seat.sym A.f) (Arm.m D) + tap (Seat.sym A.p)) q4
                                                                         have q6 := Test.subleft (tap (Y J)) (Test.subleft (tap (X J) 1) q5)
                                                                         exact Test.both (Test.both (Test.subleft (tap (Y J)) q3) q6) (@Test.subleft _ _ _ _ _ (@Test.subright _ _ _ _ _ (@le_refl _ _ _)))))
      (h.f0.trans (by (set_option backward.isDefEq.respectTransparency false in
                       have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (Stage.foot T)
                       have q2 := Test.subleft (tap (Seat.sym A.p)) (Test.subleft (tap (Seat.sym A.f) (Arm.m D)) q1)
                       have q3 := Test.subleft (tap (X J) 1) (Test.subleft (tap (Arm.y A)) q2)
                       exact Test.subleft (tap (Y J)) q3)))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                  have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.f) (Arm.m D))
                                                                  have q2 := Test.subleft (tap (Seat.sym A.p)) (Test.subright (Stage.foot T) q1)
                                                                  have q3 := Test.subleft (tap (X J) 1) (Test.subleft (tap (Arm.y A)) q2)
                                                                  exact Test.subleft (tap (Y J)) q3))) (by 
                                             (set_option backward.isDefEq.respectTransparency false in
                                              have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Y J))
                                              exact Test.subright (Stage.foot T + tap (Seat.sym A.f) (Arm.m D) + tap (Seat.sym A.p) + tap (Arm.y A) + tap (X J) 1) q1))) (by 
                                                        (set_option backward.isDefEq.respectTransparency false in
                                                         have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.p))
                                                         have q2 := Test.subright (Stage.foot T + tap (Seat.sym A.f) (Arm.m D)) q1
                                                         have q3 := Test.subleft (tap (X J) 1) (Test.subleft (tap (Arm.y A)) q2)
                                                         exact Test.subleft (tap (Y J)) q3)))

  have r : (A.cut.foyer T).Bid none
      (G.stamp 0 + tap J.F + tap A.f.sym + tap A.p.sym 1) I.vol := by
    have z := h.boot_zero 0 1
    rw [zero_mul,zero_add,one_mul] at z
    have k : (A.cut.foyer T).Knows G (A.deck T) :=
      .add (.add (.le (Test.fst_le.trans Test.fst_le)) h.y) (Live.tap h.liveX _)
    have z := z.furnish (by rw [Arm.Loaded.deck_stamp]; unfold Arm.deck; (suffices q0 : @LE.le ℝ _ 0 1 from (by
                                                                             set_option backward.isDefEq.respectTransparency false in
                                                                             have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (Stage.foot T + tap (Seat.sym A.f))
                                                                             have q2 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.p) 1)
                                                                             have q3 := Test.subright (Stage.foot T + tap (Seat.sym A.f)) q2
                                                                             exact Test.both (Test.subleft (tap (Seat.sym A.p) 1) q1) (Test.subtap q3 q0))); norm_num) k
    exact z.down (Test.both (Test.both (Test.both Test.snd_le (h.f0.trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                               have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (Stage.foot T)
                                                                               have q2 := Test.subleft (tap (Seat.sym A.p) 1) (Test.subleft (tap (Seat.sym A.f)) q1)
                                                                               exact Test.subleft (Test.stamp G 0) q2))))
      (by (set_option backward.isDefEq.respectTransparency false in
           have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.f))
           have q2 := Test.subleft (tap (Seat.sym A.p) 1) (Test.subright (Stage.foot T) q1)
           exact Test.subleft (Test.stamp G 0) q2))) (by (set_option backward.isDefEq.respectTransparency false in
                                                          have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.p) 1)
                                                          have q2 := Test.subright (Stage.foot T + tap (Seat.sym A.f)) q1
                                                          exact Test.subleft (Test.stamp G 0) q2)))

  have c := (h.R.trampoline h.small A.f h.typeF (b := -1) (by norm_num)).joint A.p l r
  rw [show (2:ℝ)+ -1 = 1 by norm_num] at c
  change (A.cut.foyer T).Bid none
    (G + tap J.F 1 + tap A.f.sym (Arm.m D) + tap A.p.sym 1 + tap A.z 1) _ at c
  unfold G at c
  exact (c.down (Test.both (Test.both
    (h.do_tape (by (set_option backward.isDefEq.respectTransparency false in
                    have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (Stage.foot T)
                    have q2 := Test.subleft (tap (X J) 1) (Test.subleft (tap (Arm.y A)) q1)
                    have q3 := Test.subleft (tap (Seat.sym A.f) (Arm.m D)) (Test.subleft (tap (F J) 1) q2)
                    exact Test.subleft (tap (Arm.z A) 1) (Test.subleft (tap (Seat.sym A.p) 1) q3))) (by 
                             (set_option backward.isDefEq.respectTransparency false in
                              have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.f) (Arm.m D))
                              have q2 := Test.subright (Stage.foot T + tap (Arm.y A) + tap (X J) 1 + tap (F J) 1) q1
                              exact Test.subleft (tap (Arm.z A) 1) (Test.subleft (tap (Seat.sym A.p) 1) q2))) (by 
                                       (set_option backward.isDefEq.respectTransparency false in
                                        have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.p) 1)
                                        have q2 := Test.subright (Stage.foot T + tap (Arm.y A) + tap (X J) 1 + tap (F J) 1 + tap (Seat.sym A.f) (Arm.m D)) q1
                                        exact Test.subleft (tap (Arm.z A) 1) q2)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                       have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Arm.y A))
                                                                                       have q2 := Test.subleft (tap (X J) 1) (Test.subright (Stage.foot T) q1)
                                                                                       have q3 := Test.subleft (tap (Seat.sym A.f) (Arm.m D)) (Test.subleft (tap (F J) 1) q2)
                                                                                       exact Test.subleft (tap (Arm.z A) 1) (Test.subleft (tap (Seat.sym A.p) 1) q3))) (by 
                                                           (set_option backward.isDefEq.respectTransparency false in
                                                            have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Arm.z A) 1)
                                                            exact Test.subright (Stage.foot T + tap (Arm.y A) + tap (X J) 1 + tap (F J) 1 + tap (Seat.sym A.f) (Arm.m D) + tap (Seat.sym A.p) 1) q1)))
    (by (set_option backward.isDefEq.respectTransparency false in
         have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (X J) 1)
         have q2 := Test.subleft (tap (F J) 1) (Test.subright (Stage.foot T + tap (Arm.y A)) q1)
         have q3 := Test.subleft (tap (Seat.sym A.p) 1) (Test.subleft (tap (Seat.sym A.f) (Arm.m D)) q2)
         exact Test.subleft (tap (Arm.z A) 1) q3))) (by (set_option backward.isDefEq.respectTransparency false in
                                                         have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (F J) 1)
                                                         have q2 := Test.subright (Stage.foot T + tap (Arm.y A) + tap (X J) 1) q1
                                                         have q3 := Test.subleft (tap (Seat.sym A.p) 1) (Test.subleft (tap (Seat.sym A.f) (Arm.m D)) q2)
                                                         exact Test.subleft (tap (Arm.z A) 1) q3)))).mono (by unfold bid Arm.dues; linarith only)

end Runs
end Trio
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
