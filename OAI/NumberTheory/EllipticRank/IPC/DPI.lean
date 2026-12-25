-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.IPC.Slide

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

variable {g : Grid} {K I : Shape g} {τ : E.Trace} {A G : Exact E.Ω}
  {x y : E.Ω → (K.prod I).Label}

lemma dpi (s : A.stamp 0 = A) (g : τ.Good G)
    (top : A + tap x ≤ G.stamp 0) (bottom : G.stamp 0 ≤ A + tap x)
    {p : ℝ} (b : τ.Bid none (A + tap x (-1) + tap (right x)) p)
    (l : τ.Live A y) :
    τ.H G (right x - right y) ≤ τ.H G (x-y) + p := by
  have L : τ.Live G (x-y) := by
    apply Live.map₂ (f := x) (g := y) (k := (· - ·))
    · exact .blind (by simpa using Test.snd_le.trans top)
    · exact l.trans (.blind (by rw [s]; exact Test.fst_le.trans top))
  have b := b.free (Live.at_depth l 0) (by rw [s]; (set_option backward.isDefEq.respectTransparency false in
                                                    rename_i qi1
                                                    have q1 := Test.subleft (tap x (-1)) (@le_refl (Exact (Ω E)) Test.instPreorder A)
                                                    exact Test.subleft (tap (right x)) q1))
  have b := (g.H_bid L).stitch (E := E) (v := none) (T := A + tap (x-y) + tap (right (x-y)) 1) b (by
    refine .add (.add (.retain_plain ?_ ?_) ?_) ?_
    · exact (Test.fst_le.trans top).trans Test.fst_le
    · rw [s]; (set_option backward.isDefEq.respectTransparency false in
               rename_i qi1 _
               have q1 := Test.subleft (tap x (-1)) (@le_refl (Exact (Ω E)) Test.instPreorder A)
               exact Test.subleft (tap y) (Test.subleft (tap (right x)) q1))
    · exact .tap 1 (-1) (by (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 _
                             have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (x - y) 1)
                             exact Test.subright (Test.stamp G 0) q1))
        (Test.tap_sub (by (set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1 _
                           have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap x (-1))
                           have q2 := Test.subleft (tap (right x)) (Test.subright A q1)
                           exact Test.subleft (tap y) q2)) (by (suffices q0 : @LE.le ℝ _ (-1) 0 from (by
                                                                   set_option backward.isDefEq.respectTransparency false in
                                                                   rename_i qi1 _
                                                                   have q1 := Test.subright (A + tap x (-1) + tap (right x)) (@le_refl (Exact (Ω E)) Test.instPreorder (tap y))
                                                                   exact Test.subtap q1 q0)); norm_num)) (by norm_num)
    · exact .tap 1 0 (tap_right (by (set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1 _
                                     have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (x - y) 1)
                                     exact Test.subright (Test.stamp G 0) q1)))
        (Test.tap_sub (by (set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1 _
                           have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (right x))
                           exact Test.subleft (tap y) (Test.subright (A + tap x (-1)) q1))) (tap_right (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                            rename_i qi1 _
                                                                                                            exact Test.subright (A + tap x (-1) + tap (right x)) (@le_refl (Exact (Ω E)) Test.instPreorder (tap y)))))) (by norm_num))

  have b := b.free (Live.at_depth l 0) (by rw [s]; (set_option backward.isDefEq.respectTransparency false in
                                                    rename_i qi1 _ _
                                                    have q1 := Test.subleft (tap (x - y)) (@le_refl (Exact (Ω E)) Test.instPreorder A)
                                                    exact Test.subleft (tap (right (x - y)) 1) q1))
  refine (b.down ?_).boundH g (live_right L)
  exact Test.both (bottom.trans (Test.both (by (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1 _ _ _
                                                have q1 := Test.subleft (tap (x - y)) (@le_refl (Exact (Ω E)) Test.instPreorder A)
                                                exact Test.subleft (tap y) (Test.subleft (tap (right (x - y)) 1) q1)))
    (Test.tap_of_sub y (by (set_option backward.isDefEq.respectTransparency false in
                            rename_i qi1 _ _ _
                            have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (x - y))
                            have q2 := Test.subleft (tap (right (x - y)) 1) (Test.subright A q1)
                            exact Test.subleft (tap y) q2)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                 rename_i qi1 _ _ _
                                                                 exact Test.subright (A + tap (x - y) + tap (right (x - y)) 1) (@le_refl (Exact (Ω E)) Test.instPreorder (tap y))))))) (by 
                                                  (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1 _ _ _
                                                   have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (right (x - y)) 1)
                                                   exact Test.subleft (tap y) (Test.subright (A + tap (x - y)) q1)))

namespace Draw

variable {K I : Shape P.g} (a : Bundle P.W (K.prod I))
  {T : D.Stage} (x : D.Draw a.slots)

lemma light_good (g : T.Safe) (mx : x.box ⊆ T.box) (s d) :
    T.τ.Good (T.base x.box + tap (x.beam a) s + tap (right (x.beam a)) d) :=
  (x.slide_good a g mx s).transfer
    (.add (.le le_rfl) (.blind (by
      rw [Test.add_stamp]; exact (tap_right le_rfl).trans Test.snd_le)))
    (.le Test.fst_le)

lemma light (g : T.Sound) (mx : x.box ⊆ T.box) {s d : ℝ} (h : |s| ≤ 1) (k : s ≤ d) :
    T.τ.p (T.base x.box + tap (x.beam a) s + tap (right (x.beam a)) d) ≤
      s * wr a + we a + (d-s) * T.τ.H T.foot (right (x.beam a)) := by
  exact ((x.slide a g mx h).extend (by
      simpa using (show T.τ.Knows (T.base x.box + tap (x.beam a) s) T.foot from
        .add (.le (T.base_le _)) (Live.tap (x.live_beam a mx) _)))
    g.good (live_right (x.live_beam a mx)) (tap_right Test.snd_le) d k).cold
    (x.light_good a g.toSafe mx s d)

lemma light_lower (g : T.Sound) (mx : x.box ⊆ T.box) :
    T.τ.H T.foot (right (x.beam a)) ≤
      T.τ.p (T.base x.box + tap (x.beam a) (-1) + tap (right (x.beam a))) + (wr a + we a) := by

  have b := x.slide a g mx (show |(1:ℝ)| ≤ 1 by norm_num)
  rw [one_mul] at b
  refine ((x.light_good a g.toSafe mx (-1) 0).bid.stitch b ?_).boundH g.good
    (live_right (x.live_beam a mx))
  rw [T.foot_stamp]
  exact .add (.down (.add (.retain_plain (by (set_option backward.isDefEq.respectTransparency false in
                                              have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (Stage.base T (box x))
                                              exact Test.subleft (tap (right (beam a x))) (Test.subleft (tap (beam a x) (-1)) q1))) (by
                                                       rw [T.base_stamp]; (set_option backward.isDefEq.respectTransparency false in
                                                                           have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (Stage.base T (box x))
                                                                           exact Test.subleft (tap (beam a x) 1) q1)))
    (.tap (-1) 1 (by (set_option backward.isDefEq.respectTransparency false in
                      have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (beam a x) (-1))
                      exact Test.subleft (tap (right (beam a x))) (Test.subright (Stage.base T (box x)) q1))) (by 
                               (set_option backward.isDefEq.respectTransparency false in
                                have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (beam a x) 1)
                                exact Test.subright (Stage.base T (box x)) q1)) (by norm_num))) (x.reset a mx))
    (.tap 0 1 (by (set_option backward.isDefEq.respectTransparency false in
                   have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (right (beam a x)))
                   exact Test.subright (Stage.base T (box x) + tap (beam a x) (-1)) q1)) (
                         tap_right (by (set_option backward.isDefEq.respectTransparency false in
                                        have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (beam a x) 1)
                                        exact Test.subright (Stage.base T (box x)) q1))) (by simp))

lemma light_price (g : T.Sound) (mx : x.box ⊆ T.box) :
    T.τ.p (T.base x.box + tap (x.beam a) (-1) + tap (right (x.beam a))) ≤
      -wr a + we a + T.τ.H T.foot (right (x.beam a)) := by
  simpa using x.light a g mx (s := -1) (d := 0) (by norm_num) (by norm_num)

end Draw
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
