-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.IPC.Deck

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

lemma Ready.T_zip {α β : Shape P.g} {x y} (R : D.Ready)
    (hx : D.machine.Typed α x) (hy : D.machine.Typed β y) (f) :
    Mist (D.machine.T f (α.prod β) (zip x y))
      (zip (D.machine.T f α x) (D.machine.T f β y)) := by
  intro τ d
  have g := R.typed_zip hx hy
  have b := ((R.T_left f g).symm τ d).add ((R.T_right f g).symm τ d)
  rw [add_zero] at b
  have u := b.down (tap_zip Test.fst_le Test.snd_le)
  exact u

namespace Arm
variable {K I : Shape P.g} {a : Bundle P.W (K.prod I)}
  {A : D.Arm a} {T : D.Stage}

namespace Loaded
variable (h : A.Loaded T)
include h

private lemma recoup :
    (A.cut.foyer T).Bid none
      (T.foot + tap A.f.sym (m D) + tap A.y + tap A.p.sym + tap A.z)
      (A.cut.charge T - I.vol + P.s.dust) := by
  let B d s := T.foot + tap A.f.sym d + tap A.y + tap A.p.sym s + tap A.z s
  have l : (A.cut.foyer T).Bid none (B (m D) 1) (A.cut.charge T) := by
    refine ((h.feasible.good h.g.toSafe).bid).down ?_
    rw [tape]
    exact Test.both (Test.both (Test.both (Test.both
      (h.foot (d := 0) (by (set_option backward.isDefEq.respectTransparency false in
                            have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (Stage.base T (Draw.box A.x))
                            exact Test.subright (tap (Arm.img A) + tap (Seat.sym A.f) (m D) + tap (Seat.sym A.p) 1 + tap (Arm.z A) 1) (Test.subleft (tap (out A)) q1))) (by 
                                     (set_option backward.isDefEq.respectTransparency false in
                                      have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Arm.img A))
                                      have q2 := Test.subleft (tap (Seat.sym A.p) 1) (Test.subleft (tap (Seat.sym A.f) (m D)) q1)
                                      exact Test.subleft (Stage.base T (Draw.box A.x) + tap (out A)) (Test.subleft (tap (Arm.z A) 1) q2))) (by 
                                               (set_option backward.isDefEq.respectTransparency false in
                                                have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (out A))
                                                exact Test.subright (tap (Arm.img A) + tap (Seat.sym A.f) (m D) + tap (Seat.sym A.p) 1 + tap (Arm.z A) 1) (Test.subright (Stage.base T (Draw.box A.x)) q1))) le_rfl) (by 
                                                                 (set_option backward.isDefEq.respectTransparency false in
                                                                  have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.f) (m D))
                                                                  have q2 := Test.subleft (tap (Seat.sym A.p) 1) (Test.subright (tap (Arm.img A)) q1)
                                                                  exact Test.subleft (Stage.base T (Draw.box A.x) + tap (out A)) (Test.subleft (tap (Arm.z A) 1) q2))))
      (of_zip_right (left A.src) (by change tap A.out ≤ _; (set_option backward.isDefEq.respectTransparency false in
                                                            have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (out A))
                                                            exact Test.subright (tap (Arm.img A) + tap (Seat.sym A.f) (m D) + tap (Seat.sym A.p) 1 + tap (Arm.z A) 1) (Test.subright (Stage.base T (Draw.box A.x)) q1))))) (by 
                                                                       (set_option backward.isDefEq.respectTransparency false in
                                                                        have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.p) 1)
                                                                        have q2 := Test.subright (tap (Arm.img A) + tap (Seat.sym A.f) (m D)) q1
                                                                        exact Test.subleft (Stage.base T (Draw.box A.x) + tap (out A)) (Test.subleft (tap (Arm.z A) 1) q2)))) (by 
                                                                                  (set_option backward.isDefEq.respectTransparency false in
                                                                                   have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Arm.z A) 1)
                                                                                   have q2 := Test.subright (tap (Arm.img A) + tap (Seat.sym A.f) (m D) + tap (Seat.sym A.p) 1) q1
                                                                                   exact Test.subleft (Stage.base T (Draw.box A.x) + tap (out A)) q2))

  have r : (A.cut.foyer T).Bid none (B 0 (-1)) (-I.vol + P.s.dust) := by
    have j := h.R.forward I h.small A.f _ h.type_p (-1) 0 (A.cut.foyer T)

    rw [add_zero,mul_zero,abs_neg,abs_one,abs_zero,add_zero,one_mul] at j
    have k := Live.at_depth (h.live_y (A.cut.foyer T)) 0
    simp only [Test.add_stamp,tap,Test.exact_stamp] at k
    have i := h.boot_zero 0 (-1)
    rw [zero_mul,zero_add,neg_one_mul] at i
    unfold B
    rw [add_right_comm _ _ (tap A.p.sym _)]
    exact (i.free k (Test.both (h.img.trans (by (set_option backward.isDefEq.respectTransparency false in
                                                 have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (Stage.foot T)
                                                 exact Test.subleft (tap (Seat.sym A.p) (-1)) (Test.subleft (tap (Seat.sym A.f)) q1)))) (by 
                                                           (set_option backward.isDefEq.respectTransparency false in
                                                            have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.f))
                                                            exact Test.subleft (tap (Seat.sym A.p) (-1)) (Test.subright (Stage.foot T) q1))))).use j (by 
                                                                             (set_option backward.isDefEq.respectTransparency false in
                                                                              have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.f))
                                                                              have q2 := Test.subleft (tap (Seat.sym A.p) (-1)) (Test.subright (Stage.foot T) q1)
                                                                              exact Test.both (@Test.subleft _ _ _ _ _ (@Test.subright _ _ _ _ _ (@le_refl _ _ _))) (Test.subleft (Test.exact 0 (Arm.y A)) q2)))

  unfold B at l r
  refine (l.stitch r (.add (.add (.add (.add
    (.retain_plain (by (set_option backward.isDefEq.respectTransparency false in
                        have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (Stage.foot T)
                        have q2 := Test.subleft (tap (Arm.y A)) (Test.subleft (tap (Seat.sym A.f) (m D)) q1)
                        exact Test.subleft (tap (Arm.z A) 1) (Test.subleft (tap (Seat.sym A.p) 1) q2))) (by
                                 rw [T.foot_stamp]; (set_option backward.isDefEq.respectTransparency false in
                                                     have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (Stage.foot T)
                                                     have q2 := Test.subleft (tap (Arm.y A)) (Test.subleft (tap (Seat.sym A.f)) q1)
                                                     exact Test.subleft (tap (Arm.z A) (-1)) (Test.subleft (tap (Seat.sym A.p) (-1)) q2))))
    (by (suffices q0 : m D ≤ m D + 0 from (by
            set_option backward.isDefEq.respectTransparency false in
            have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.f) (m D))
            have q2 := Test.subleft (tap (Arm.y A)) (Test.subright (Stage.foot T) q1)
            have q3 := Test.subleft (tap (Arm.z A) 1) (Test.subleft (tap (Seat.sym A.p) 1) q2)
            have q4 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.f))
            have q5 := Test.subleft (tap (Arm.y A)) (Test.subright (Stage.foot T) q4)
            have q6 := Test.subleft (tap (Arm.z A) (-1)) (Test.subleft (tap (Seat.sym A.p) (-1)) q5)
            exact Test.Stitch.tap _ _ q3 q6 q0)); simp)) (by (suffices q0 : @LE.le ℝ _ 0 (0 + 0) from (by
                                                                 set_option backward.isDefEq.respectTransparency false in
                                                                 have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Arm.y A))
                                                                 have q2 := Test.subright (Stage.foot T + tap (Seat.sym A.f) (m D)) q1
                                                                 have q3 := Test.subleft (tap (Arm.z A) 1) (Test.subleft (tap (Seat.sym A.p) 1) q2)
                                                                 have q4 := Test.subright (Stage.foot T + tap (Seat.sym A.f)) q1
                                                                 have q5 := Test.subleft (tap (Arm.z A) (-1)) (Test.subleft (tap (Seat.sym A.p) (-1)) q4)
                                                                 exact Test.Stitch.tap _ _ q3 q5 q0)); simp)) (by 
                                          (suffices q0 : @LE.le ℝ _ 0 (1 + -1) from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.p) 1)
                                              have q2 := Test.subright (Stage.foot T + tap (Seat.sym A.f) (m D) + tap (Arm.y A)) q1
                                              have q3 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.p) (-1))
                                              have q4 := Test.subright (Stage.foot T + tap (Seat.sym A.f) + tap (Arm.y A)) q3
                                              exact Test.Stitch.tap _ _ (Test.subleft (tap (Arm.z A) 1) q2) (Test.subleft (tap (Arm.z A) (-1)) q4) q0)); simp)) (by 
                                                           (suffices q0 : @LE.le ℝ _ 0 (1 + -1) from (by
                                                               set_option backward.isDefEq.respectTransparency false in
                                                               have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Arm.z A) 1)
                                                               have q2 := Test.subright (Stage.foot T + tap (Seat.sym A.f) (m D) + tap (Arm.y A) + tap (Seat.sym A.p) 1) q1
                                                               have q3 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Arm.z A) (-1))
                                                               have q4 := Test.subright (Stage.foot T + tap (Seat.sym A.f) + tap (Arm.y A) + tap (Seat.sym A.p) (-1)) q3
                                                               exact Test.Stitch.tap _ _ q2 q4 q0)); simp))).mono (by linarith only)

lemma floor :
    A.spark T + dues D I ≤ A.cut.charge T + 16 * P.s.fee I.vol := by
  let x := zip A.img A.p.sym
  let y := D.machine.T A.f (I.prod I) x
  let σ := T.τ.enlarge {A.p.root}
  have hx := h.R.typed_zip h.type_img h.type_p
  have v : (I.prod I).vol ≤ P.s.H := by
    have n := h.size
    rw [Shape.vol_prod] at n ⊢
    linarith only [n,K.vol_nonneg,P.s.H_pos]
  have l (d) : T.foot + tap x d ≤ T.foot + tap A.img d + tap A.p.sym d :=
    Test.both (by (set_option backward.isDefEq.respectTransparency false in
                   have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (Stage.foot T)
                   exact Test.subleft (tap (Seat.sym A.p) d) (Test.subleft (tap (Arm.img A) d) q1))) (
                         tap_zip (by (set_option backward.isDefEq.respectTransparency false in
                                      have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Arm.img A) d)
                                      exact Test.subleft (tap (Seat.sym A.p) d) (Test.subright (Stage.foot T) q1))) (by 
                                               (set_option backward.isDefEq.respectTransparency false in
                                                have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.p) d)
                                                exact Test.subright (Stage.foot T + tap (Arm.img A) d) q1)))
  have r (d) : T.foot + tap A.img d + tap A.p.sym d ≤ T.foot + tap x d :=
    Test.both (Test.both Test.fst_le (of_zip_left A.p.sym Test.snd_le))
      (of_zip_right A.img Test.snd_le)
  have a (d) := A.p.add_good (h.fire d) h.pad d
  have g (d) : σ.Good (T.foot + tap x d) :=
    (a d).transfer (.le (l d)) (.le (r d))

  have lower : A.spark T + I.vol ≤ σ.p (T.foot + tap x 1) := by
    have i := ((g 1).bid.down (r 1)).cold (a 1)
    rwa [A.p.add_p (h.fire _) h.pad,h.spark,h.R.works.dummy_rate,one_mul] at i

  let G := T.foot + tap x + tap A.f.sym (m D) + tap y
  have price :
      (σ.enlarge {A.f.root}).p G ≤ A.cut.charge T - I.vol + P.s.dust := by
    refine Bid.cold ?_ ((A.f.add_good (g 0) h.first (m D)).tap
      ((h.R.works.known A.f _ _ hx _).trans
        (.blind (by simp only [Test.add_stamp,tap,Test.exact_stamp]
                    change tap x + tap A.f.sym ≤ _; (set_option backward.isDefEq.respectTransparency false in
                                                     rename_i qi1
                                                     have q1 := @le_refl (Test plain (Ω E)) Test.instPreorder (Test.exact 0 x)
                                                     have q2 := Test.subleft (Test.exact 0 (Seat.sym A.f)) (Test.subright (Test.stamp (Stage.foot T) 0) q1)
                                                     have q3 := @le_refl (Test plain (Ω E)) Test.instPreorder (Test.exact 0 (Seat.sym A.f))
                                                     have q4 := Test.subright (Test.stamp (Stage.foot T) 0 + Test.exact 0 x) q3
                                                     exact Test.both q2 q4)))) 0)
    rw [show σ.enlarge {A.f.root} = A.cut.foyer T by rw [foyer,enlarge_comm]]
    refine (h.recoup.free ((h.R.T_zip h.type_img h.type_p A.f).may _ 0)
      (tap_zip (by change tap A.y ≤ _; (set_option backward.isDefEq.respectTransparency false in
                                        rename_i qi1
                                        have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Arm.y A))
                                        have q2 := Test.subright (Stage.foot T + tap (Seat.sym A.f) (m D)) q1
                                        exact Test.subleft (tap (Arm.z A)) (Test.subleft (tap (Seat.sym A.p)) q2))) (by
                                                 change tap A.z ≤ _; (set_option backward.isDefEq.respectTransparency false in
                                                                      rename_i qi1
                                                                      have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Arm.z A))
                                                                      exact Test.subright (Stage.foot T + tap (Seat.sym A.f) (m D) + tap (Arm.y A) + tap (Seat.sym A.p)) q1)))).down ?_
    exact Test.both (Test.both (Test.both (by (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1
                                               have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (Stage.foot T)
                                               have q2 := Test.subleft (tap (Arm.y A)) (Test.subleft (tap (Seat.sym A.f) (m D)) q1)
                                               have q3 := Test.subleft (tap (Arm.z A)) (Test.subleft (tap (Seat.sym A.p)) q2)
                                               exact Test.subleft (tap (D.machine.T A.f (Shape.prod I I) (zip (Arm.img A) (Seat.sym A.p)))) q3))
      (tap_zip (h.img.trans (by (set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1
                                 have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (Stage.foot T)
                                 have q2 := Test.subleft (tap (Arm.y A)) (Test.subleft (tap (Seat.sym A.f) (m D)) q1)
                                 have q3 := Test.subleft (tap (Arm.z A)) (Test.subleft (tap (Seat.sym A.p)) q2)
                                 exact Test.subleft (tap (D.machine.T A.f (Shape.prod I I) (zip (Arm.img A) (Seat.sym A.p)))) q3))) (by 
                                           (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qi1
                                            have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.p))
                                            have q2 := Test.subright (Stage.foot T + tap (Seat.sym A.f) (m D) + tap (Arm.y A)) q1
                                            exact Test.subleft (tap (D.machine.T A.f (Shape.prod I I) (zip (Arm.img A) (Seat.sym A.p)))) (Test.subleft (tap (Arm.z A)) q2))))) (by 
                                                       (set_option backward.isDefEq.respectTransparency false in
                                                        rename_i qi1
                                                        have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.f) (m D))
                                                        have q2 := Test.subleft (tap (Arm.y A)) (Test.subright (Stage.foot T) q1)
                                                        have q3 := Test.subleft (tap (Arm.z A)) (Test.subleft (tap (Seat.sym A.p)) q2)
                                                        exact Test.subleft (tap (D.machine.T A.f (Shape.prod I I) (zip (Arm.img A) (Seat.sym A.p)))) q3))) Test.snd_le

  have bounce := (h.R.trampoline v A.f hx (b := -1) (by norm_num)).bounce
    σ h.first T.foot (g 0)
  rw [add_neg_cancel] at bounce
  have estimate : A.spark T + I.vol + m D * E.rate D.machine.fuel ≤
      A.cut.charge T - I.vol + P.s.dust + (P.s.fee (I.prod I).vol + 3*(2*P.s.dust)) :=
    (add_le_add lower le_rfl).trans (bounce.trans (add_le_add price le_rfl))
  rw [Shape.vol_prod] at estimate
  unfold dues
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Env.rate E D.machine.fuel
   let q3 := Cut.charge (cut A) T
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
   let q5 := q3 + 16 * Scale.fee P.s (Shape.vol I)
   have q6 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q7 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q6
   have q8 := Grains.Proof.lower _ _ _ q7 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q9 := Grains.Proof.lower _ _ _ q8 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q10 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q11 := Grains.Proof.pre_pos _ 64 _ (Grains.Proof.lower _ _ _ q9 q10) Grains.Proof.eps_pos
   let q12 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q12) (@Cash.Proof.azl ℝ q12 Cash.Proof.z)
   let q14 := Cash.Proof.pre (Shape.vol I) 1 Cash.Proof.eps
   have q15 := @Cash.Proof.azr ℝ q12 (Cash.Proof.leaf ⟨1, 0, 0⟩ q14)
   have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q12 (Shape.vol I)) q13 q15
   have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 (@Shape.vol_nonneg P.g I)
   have q18 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q19 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q9 q10) (Grains.Proof.head _ _ _ _ q18)
   have q20 := Grains.Proof.lower _ _ _ q19 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q18))
   have q21 := Grains.Proof.lower _ _ _ q20 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q18)))
   have q22 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q18)))
   have q23 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q18)))
   have q24 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q21 q22) (Grains.Proof.head _ _ _ _ q23)
   have q25 := Grains.Proof.pre_pos _ 1 _ q24 Grains.Proof.eps_pos
   let q26 := Scale.H P.s
   have q27 := Cash.Proof.preR q26 _ _ _ 1 (@Cash.Proof.epsR ℝ q12 q14)
   have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨14, 0, 0⟩) (⟨14, 0, 0⟩) q27 rfl
   have q29 := Cash.Proof.hmul _ _ _ _ _ q17 (Grains.Proof.pos (⟨14, 0, 0⟩) _ q25 rfl) q28
   let q30 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q31 := Cash.Proof.preL (m D) _ _ _ 1 (@Cash.Proof.epsL ℝ q12 q30)
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 (@Eq.refl Bool true)
   have q33 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q12 (m D)) (@Cash.Proof.normAtom ℝ q12 q2) q32
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q12 q14) rfl
   have q35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q12 2) (@Cash.Proof.normAtom ℝ q12 (Shape.vol I)) q34
   have q36 := Cash.Proof.normAdd _ _ _ _ _ q33 q35 (@Cash.Proof.aj ℝ _ _ _)
   have q37 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q12 (Arm.spark A T)) q36 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   let q38 : ℝ := Nat.cast P.s.G
   let q39 := q38 ^ 64
   let q40 := q39⁻¹
   let q41 := Cash.Proof.pre q40 1 Cash.Proof.eps
   have q42 := Cash.Proof.preL (Shape.vol I) _ _ _ 1 (@Cash.Proof.epsL ℝ q12 q41)
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 (@Eq.refl Bool true)
   have q44 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q12 (Shape.vol I)) (@Cash.Proof.normAtom ℝ q12 q40) q43
   have q45 := Eq.trans (@Cash.Rules.div_rule ℝ q12 (Shape.vol I) q39) q44
   have q46 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q12 (q26⁻¹)) q45 (@Cash.Proof.aj ℝ _ _ _)
   let q47 := Cash.Proof.pre q26⁻¹ 1 Cash.Proof.eps
   have q48 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q12 q47) rfl
   let q49 := Cash.Proof.pre (Shape.vol I) 1 q41
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q12 q49) (@Eq.refl Bool true)
   let q51 := Cash.Proof.leaf ⟨16, 0, 0⟩ q47
   let q52 := Cash.Proof.leaf ⟨16, 0, 0⟩ q49
   have q53 := Cash.Proof.mulR _ _ _ _ _ _ q48 q50 (@Cash.Proof.aj ℝ q12 q51 q52)
   have q54 := Cash.Proof.normMul _ (Scale.dust P.s + Shape.vol I / q39) _ _ _ (@Cash.Proof.normNat ℝ q12 16) q46 q53
   have q55 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q12 q3) q54 (@Cash.Proof.aj ℝ _ _ _)
   let q56 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q57 := @Cash.Proof.cLeaf ℝ q12 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q58 := @Cash.Proof.cLeaf ℝ q12 q47 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
   have q59 := @Cash.Proof.cLeaf ℝ q12 q49 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
   have q60 := @Cash.Proof.both ℝ _ q51 q52 (Cash.Proof.leaf ⟨0, 16, 0⟩ q47) (Cash.Proof.leaf ⟨0, 16, 0⟩ q49) Cash.Proof.z Cash.Proof.z Cash.Proof.z q58 q59 (@Cash.Proof.azl ℝ q12 Cash.Proof.z)
   have q61 := Cash.Proof.both _ _ _ _ _ _ _ q57 q60 (@Cash.Proof.azl ℝ q12 Cash.Proof.z)
   have q62 := Cash.Proof.normSub _ _ _ _ _ q37 (Cash.Proof.normNeg q5 _ _ q55 q61) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q64 := Cash.Proof.preR q38 _ _ _ 64 (@Cash.Proof.epsR ℝ q12 q56)
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q64 rfl
   let q66 := Cash.Proof.pre (m D) 1 q30
   have q67 := Cash.Proof.preR q38 _ _ _ 64 (@Cash.Proof.epsR ℝ q12 q66)
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 (@Eq.refl Bool true)
   let q69 := Cash.Proof.pre q38 64 q56
   let q70 := Cash.Proof.leaf ⟨0, 1, 0⟩ q69
   let q71 := Cash.Proof.pre q38 64 q66
   let q72 := Cash.Proof.leaf ⟨1, 0, 0⟩ q71
   have q73 := Cash.Proof.mulL _ _ _ _ _ _ q65 q68 (@Cash.Proof.aj ℝ q12 q70 q72)
   let q74 := Cash.Proof.pre (Arm.spark A T) 1 Cash.Proof.eps
   have q75 := Cash.Proof.preR q38 _ _ _ 64 (@Cash.Proof.epsR ℝ q12 q74)
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q75 rfl
   have q77 := Cash.Proof.preR q38 _ _ _ 64 (@Cash.Proof.epsR ℝ q12 q14)
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q77 rfl
   let q79 := Cash.Proof.pre q38 64 q74
   let q80 := Cash.Proof.leaf ⟨1, 0, 0⟩ q79
   let q81 := Cash.Proof.pre q38 64 q14
   let q82 := Cash.Proof.leaf ⟨2, 0, 0⟩ q81
   have q83 := Cash.Proof.mulL _ _ _ _ _ _ q76 q78 (@Cash.Proof.aj ℝ q12 q80 q82)
   have q84 := Cash.Proof.mulL _ _ _ _ _ _ q73 q83 (@Cash.Proof.aj ℝ _ _ _)
   have q85 := Cash.Proof.preR q38 _ _ _ 64 (@Cash.Proof.epsR ℝ q12 q47)
   have q86 := Cash.Proof.mLeaf _ _ _ (⟨0, 16, 0⟩) (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) q85 rfl
   have q87 := @Cash.Proof.preR ℝ _ q38 q49 Cash.Proof.eps q49 64 (@Cash.Proof.epsR ℝ q12 q49)
   have q88 := Cash.Proof.mLeaf _ _ _ (⟨0, 16, 0⟩) (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) q87 (@Eq.refl Bool true)
   let q89 := Cash.Proof.pre q38 64 q47
   let q90 := Cash.Proof.leaf ⟨0, 16, 0⟩ q89
   let q91 := Cash.Proof.pre q38 64 q49
   let q92 := Cash.Proof.leaf ⟨0, 16, 0⟩ q91
   have q93 := Cash.Proof.mulL _ _ _ _ _ _ q86 q88 (@Cash.Proof.aj ℝ q12 q90 q92)
   have q94 := Cash.Proof.mulL _ _ _ _ _ _ q84 q93 (@Cash.Proof.aj ℝ _ _ _)
   have q96 := Cash.Proof.preB q38 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q12 Cash.Proof.eps)
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q96 rfl
   have q98 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ q38 _ (@Cash.Proof.normAtom ℝ _ q38)) q97
   have q99 := Cash.Proof.preB q38 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q12 Cash.Proof.eps)
   have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q99 rfl
   have q101 := Cash.Proof.preB q38 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q12 Cash.Proof.eps)
   have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q101 rfl
   have q103 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q98 q100) q102
   have q104 := Cash.Proof.preB q38 _ _ _ 8 8 (@Cash.Proof.epsL ℝ q12 Cash.Proof.eps)
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q104 rfl
   have q106 := Cash.Proof.preB q38 _ _ _ 16 16 (@Cash.Proof.epsL ℝ q12 Cash.Proof.eps)
   have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q106 rfl
   have q108 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q103 q105) q107
   have q109 := Cash.Proof.preB q38 _ _ _ 32 32 (@Cash.Proof.epsL ℝ q12 Cash.Proof.eps)
   have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q109 rfl
   have q111 := Cash.Proof.preL q38 _ _ _ 64 (@Cash.Proof.epsL ℝ q12 q41)
   have q112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q111 rfl
   have q113 := @Cash.Proof.ajs ℝ q12 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q38 64 q41)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q114 := Grains.Proof.invert _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q108 q110) (@Cash.Proof.normAtom ℝ q12 q40) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q11 rfl) q112 q113
   have q115 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsL ℝ q12 q14) rfl
   have q116 := @Cash.Proof.preR ℝ _ (Shape.vol I) q41 Cash.Proof.eps q41 1 (@Cash.Proof.epsR ℝ q12 q41)
   have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.preL ℝ _ q38 q41 q14 q49 64 q116) (@Eq.refl Bool true)
   have q118 := Cash.Proof.mulL _ _ _ _ _ _ q115 q117 (@Cash.Proof.aj ℝ _ _ _)
   have q119 := @Cash.Proof.aj ℝ q12 q82 (Cash.Proof.leaf ⟨0, 16, 0⟩ q14)
   let q120 := Cash.Proof.node q82 (Cash.Proof.leaf ⟨0, 16, 0⟩ q14)
   have q121 := Cash.Proof.left1 _ _ _ _ _ q119 (@Cash.Proof.aj ℝ q12 q80 q120)
   let q122 := Cash.Proof.node q70 q72
   let q123 := Cash.Proof.node q80 q120
   have q124 := Cash.Proof.left1 _ _ _ _ _ q121 (@Cash.Proof.aj ℝ q12 q122 q123)
   have q125 := @Cash.Proof.cLeaf ℝ q12 q91 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
   have q126 := @Cash.Proof.left1 ℝ _ q90 q92 (Cash.Proof.leaf ⟨16, 0, 0⟩ q91) Cash.Proof.z q90 q125 (@Cash.Proof.azr ℝ q12 q90)
   have q127 := @Cash.Proof.aj ℝ q12 (Cash.Proof.node q122 q123) q90
   have q129 := Cash.Proof.preR q26 _ _ _ 1 (@Cash.Proof.epsR ℝ q12 q56)
   have q130 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q38 _ _ _ 64 q129) (@Eq.refl Bool true)
   have q131 := Cash.Proof.preR q26 _ _ _ 1 (@Cash.Proof.epsR ℝ q12 q66)
   let q132 := Cash.Proof.pre q26 1 q66
   have q133 := @Cash.Proof.preL ℝ _ q38 q66 (Cash.Proof.pre q26 1 Cash.Proof.eps) q132 64 q131
   have q134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q133 (@Eq.refl Bool true)
   let q135 := Cash.Proof.pre q38 64 (Cash.Proof.pre q26 1 q56)
   let q136 := Cash.Proof.leaf ⟨0, 1, 0⟩ q135
   let q137 := Cash.Proof.pre q38 64 q132
   let q138 := Cash.Proof.leaf ⟨1, 0, 0⟩ q137
   have q139 := Cash.Proof.mulL _ _ _ _ _ _ q130 q134 (@Cash.Proof.ajs ℝ q12 q136 q138)
   have q140 := Cash.Proof.preR q26 _ _ _ 1 (@Cash.Proof.epsR ℝ q12 q74)
   have q141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q38 _ _ _ 64 q140) (@Eq.refl Bool true)
   have q142 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.preL ℝ _ q38 q14 _ _ 64 q27) rfl
   have q143 := Cash.Proof.mLeaf _ _ _ (⟨0, 16, 0⟩) (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) q27 rfl
   let q144 := Cash.Proof.pre q26 1 q14
   let q145 := Cash.Proof.pre q38 64 q144
   let q146 := Cash.Proof.leaf ⟨2, 0, 0⟩ q145
   let q147 := Cash.Proof.leaf ⟨0, 16, 0⟩ q144
   have q148 := Cash.Proof.mulL _ _ _ _ _ _ q142 q143 (@Cash.Proof.aj ℝ q12 q146 q147)
   let q149 := Cash.Proof.pre q38 64 (Cash.Proof.pre q26 1 q74)
   let q150 := Cash.Proof.leaf ⟨1, 0, 0⟩ q149
   let q151 := Cash.Proof.node q146 q147
   have q152 := Cash.Proof.mulL _ _ _ _ _ _ q141 q148 (@Cash.Proof.aj ℝ q12 q150 q151)
   have q153 := Cash.Proof.mulL _ _ _ _ _ _ q139 q152 (@Cash.Proof.ajs ℝ _ _ _)
   have q154 := Cash.Proof.preR q26 _ _ _ 1 (@Cash.Proof.epsR ℝ q12 q47)
   have q155 := Cash.Proof.mLeaf _ _ _ (⟨0, 16, 0⟩) (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (Cash.Proof.preL q38 _ _ _ 64 q154) (@Eq.refl Bool true)
   let q156 := Cash.Proof.pre q26 1 q47
   let q157 := Cash.Proof.pre q38 64 q156
   have q158 := @Cash.Proof.ajs ℝ q12 (Cash.Proof.node (Cash.Proof.node q150 q151) (Cash.Proof.node q138 q136)) (Cash.Proof.leaf ⟨0, 16, 0⟩ q157)
   let q160 := Cash.Proof.pre q38 64 Cash.Proof.eps
   have q161 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsL ℝ q12 q160) rfl
   have q162 := @Cash.Proof.preR ℝ _ q38 q156 Cash.Proof.eps q156 64 (@Cash.Proof.epsR ℝ q12 q156)
   have q163 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) q162 (@Eq.refl Bool true)
   have q164 := @Cash.Proof.aj ℝ q12 (Cash.Proof.leaf ⟨0, 16, 0⟩ q160) (Cash.Proof.leaf ⟨16, 0, 0⟩ q157)
   have q165 := Cash.Proof.preL q26 _ _ _ 1 (@Cash.Proof.epsL ℝ q12 q47)
   have q166 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q165 rfl
   have q167 := @Cash.Proof.ajs ℝ q12 (Cash.Proof.leaf ⟨1, 0, 0⟩ q156) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q168 := Grains.Proof.invert _ _ _ _ _ (@Cash.Proof.normAtom ℝ q12 q26) (@Cash.Proof.normAtom ℝ q12 (q26⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q25 rfl) q166 q167
   have q169 := Cash.Proof.heqMul _ _ _ q168 (Cash.Proof.mulL _ _ _ _ _ _ q161 q163 q164)
   have q171 := @Cash.Proof.cLeaf ℝ q12 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q172 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q12 (Shape.vol I)) q171
   have q173 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q12 q3) q172 (@Cash.Proof.aj ℝ _ _ _)
   let q174 := Cash.Proof.leaf ⟨1, 0, 0⟩ q56
   let q175 := Cash.Proof.node q174 (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
   have q176 := @Cash.Proof.aj ℝ q12 q175 (Cash.Proof.leaf ⟨1, 0, 0⟩ q47)
   have q177 := Cash.Proof.normAdd _ _ _ _ _ q173 (@Cash.Proof.normAtom ℝ q12 (q26⁻¹)) q176
   let q178 := Shape.vol I + Shape.vol I
   have q179 := @Cash.Proof.aLeaf ℝ q12 q14 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q180 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q12 (Shape.vol I)) (@Cash.Proof.normAtom ℝ q12 (Shape.vol I)) q179
   have q181 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q42 rfl
   let q182 := Cash.Proof.leaf ⟨2, 0, 0⟩ q14
   let q183 := Cash.Proof.leaf ⟨2, 0, 0⟩ q49
   have q184 := @Cash.Proof.normMul ℝ _ q178 q40 q182 (Cash.Proof.leaf ⟨1, 0, 0⟩ q41) q183 q180 (@Cash.Proof.normAtom ℝ q12 q40) q181
   have q185 := Eq.trans (@Cash.Rules.div_rule ℝ q12 q178 q39) q184
   have q186 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q12 (q26⁻¹)) q185 (@Cash.Proof.aj ℝ _ _ q183)
   have q187 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨2, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsL ℝ q12 q47) rfl
   have q188 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q12 q47) rfl
   have q189 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q12 2) (@Cash.Proof.normAtom ℝ q12 (q26⁻¹)) q188
   have q190 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q12 3) q189 q187
   have q191 := @Cash.Proof.aLeaf ℝ q12 q47 (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨7, 0, 0⟩) rfl
   have q192 := @Cash.Proof.aj ℝ q12 (Cash.Proof.leaf ⟨7, 0, 0⟩ q47) q183
   have q193 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   have q194 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q195 := 3 * (2 * Scale.dust P.s)
   have q196 := Cash.Proof.normAdd (Scale.dust P.s + q178 / q39) q195 _ _ _ q186 q190 (Cash.Proof.left0 _ _ _ _ _ q191 q192)
   have q197 := @Cash.Proof.aLeaf ℝ q12 q47 (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) (⟨8, 0, 0⟩) rfl
   let q198 := Cash.Proof.leaf ⟨8, 0, 0⟩ q47
   have q199 := Cash.Proof.right0 _ _ _ _ _ q197 (@Cash.Proof.aj ℝ q12 q198 q183)
   let q200 := Cash.Proof.node q198 q183
   have q201 := Cash.Proof.left1 _ _ _ _ _ q199 (@Cash.Proof.aj ℝ q12 q175 q200)
   let q202 := Scale.fee P.s q178 + q195
   have q203 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q12 (Arm.spark A T)) (@Cash.Proof.normAtom ℝ q12 (Shape.vol I)) (@Cash.Proof.aj ℝ _ _ _)) q33 (@Cash.Proof.ajs ℝ _ _ _)
   have q204 := @Cash.Proof.cLeaf ℝ q12 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q205 := @Cash.Proof.cLeaf ℝ q12 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q206 := Cash.Proof.both _ _ _ _ _ _ _ q205 q171 (@Cash.Proof.azl ℝ q12 Cash.Proof.z)
   have q207 := Cash.Proof.both _ _ _ _ _ _ _ q204 q206 (@Cash.Proof.azl ℝ q12 Cash.Proof.z)
   let q208 := Cash.Proof.leaf ⟨0, 1, 0⟩ q66
   have q209 := @Cash.Proof.aLeaf ℝ q12 q14 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have q210 := @Cash.Proof.aj ℝ q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q74) (Cash.Proof.leaf ⟨0, 2, 0⟩ q14)
   let q211 := Cash.Proof.node q174 q208
   let q212 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q74) (Cash.Proof.leaf ⟨0, 2, 0⟩ q14)
   have q213 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q12 q174 q208) (Cash.Proof.right1 _ _ _ _ _ q209 q210) (@Cash.Proof.aj ℝ q12 q211 q212)
   have q214 := @Cash.Proof.aj ℝ q12 (Cash.Proof.node q211 q212) q200
   have q215 := Cash.Proof.normSub (q3 - Shape.vol I + Scale.dust P.s + q202) _ _ _ _ (Cash.Proof.normAdd _ q202 _ _ _ q177 q196 q201) (Cash.Proof.normNeg _ _ _ q203 q207) (Cash.Proof.left0 _ _ _ _ _ q213 q214)
   have q216 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q215 estimate
   have q217 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
   have q218 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q67 rfl
   let q219 := Cash.Proof.leaf ⟨1, 0, 0⟩ q69
   let q220 := Cash.Proof.leaf ⟨0, 1, 0⟩ q71
   have q221 := Cash.Proof.mulL _ _ _ _ _ _ q217 q218 (@Cash.Proof.aj ℝ q12 q219 q220)
   have q222 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q75 rfl
   have q223 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q77 rfl
   let q224 := Cash.Proof.leaf ⟨0, 1, 0⟩ q79
   let q225 := Cash.Proof.leaf ⟨0, 2, 0⟩ q81
   have q226 := Cash.Proof.mulL _ _ _ _ _ _ q222 q223 (@Cash.Proof.aj ℝ q12 q224 q225)
   let q227 := Cash.Proof.node q219 q220
   let q228 := Cash.Proof.node q224 q225
   have q229 := Cash.Proof.mulL _ _ _ _ _ _ q221 q226 (@Cash.Proof.aj ℝ q12 q227 q228)
   have q230 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) q85 rfl
   have q231 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q87 rfl
   let q232 := Cash.Proof.leaf ⟨8, 0, 0⟩ q89
   let q233 := Cash.Proof.leaf ⟨2, 0, 0⟩ q91
   have q234 := Cash.Proof.mulL _ _ _ _ _ _ q230 q231 (@Cash.Proof.aj ℝ q12 q232 q233)
   have q235 := @Cash.Proof.aj ℝ q12 (Cash.Proof.node q227 q228) (Cash.Proof.node q232 q233)
   have q236 := Cash.Proof.hmul _ _ _ _ _ q216 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q11 rfl) (Cash.Proof.mulL _ _ _ _ _ _ q229 q234 q235)
   let q237 := Cash.Proof.node q225 q182
   have q238 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q12 q225 q182) (@Cash.Proof.aj ℝ q12 q224 q237)
   let q239 := Cash.Proof.node q224 q237
   have q240 := Cash.Proof.left1 _ _ _ _ _ q238 (@Cash.Proof.aj ℝ q12 q227 q239)
   have q241 := @Cash.Proof.cLeaf ℝ q12 q91 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   let q242 := Cash.Proof.leaf ⟨0, 2, 0⟩ q91
   have q243 := @Cash.Proof.left1 ℝ _ q232 q233 q242 Cash.Proof.z q232 q241 (@Cash.Proof.azr ℝ q12 q232)
   have q244 := @Cash.Proof.aj ℝ q12 (Cash.Proof.node q227 q239) q232
   have q245 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q12 q14) rfl
   have q246 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.preL ℝ _ q38 q41 q14 q49 64 q116) rfl
   have q247 := Cash.Proof.mulL _ _ _ _ _ _ q245 q246 (@Cash.Proof.aj ℝ q12 q182 q242)
   have q248 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q236 (Cash.Proof.heqMul _ _ _ q114 q247) (Cash.Proof.both _ _ _ _ _ _ _ q240 q243 q244)
   have q249 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q38 _ _ _ 64 q140) rfl
   have q250 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (Cash.Proof.preL q38 _ _ _ 64 q27) rfl
   have q251 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q27 rfl
   let q252 := Cash.Proof.leaf ⟨0, 2, 0⟩ q145
   let q253 := Cash.Proof.leaf ⟨2, 0, 0⟩ q144
   have q254 := Cash.Proof.mulL _ _ _ _ _ _ q250 q251 (@Cash.Proof.aj ℝ q12 q252 q253)
   let q255 := Cash.Proof.leaf ⟨0, 1, 0⟩ q149
   let q256 := Cash.Proof.node q252 q253
   have q257 := Cash.Proof.mulL _ _ _ _ _ _ q249 q254 (@Cash.Proof.aj ℝ q12 q255 q256)
   have q258 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q38 _ _ _ 64 q129) rfl
   have q259 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q133 rfl
   let q260 := Cash.Proof.leaf ⟨1, 0, 0⟩ q135
   let q261 := Cash.Proof.leaf ⟨0, 1, 0⟩ q137
   have q262 := Cash.Proof.mulL _ _ _ _ _ _ q258 q259 (@Cash.Proof.ajs ℝ q12 q260 q261)
   let q263 := Cash.Proof.node q261 q260
   let q264 := Cash.Proof.node q255 q256
   have q265 := Cash.Proof.mulL _ _ _ _ _ _ q262 q257 (@Cash.Proof.ajs ℝ q12 q263 q264)
   have q266 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (Cash.Proof.preL q38 _ _ _ 64 q154) rfl
   let q267 := Cash.Proof.node q264 q263
   let q268 := Cash.Proof.leaf ⟨8, 0, 0⟩ q157
   have q269 := Cash.Proof.mulL _ _ _ _ _ _ q265 q266 (@Cash.Proof.ajs ℝ q12 q267 q268)
   have q270 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q248 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q25 rfl) q269
   have q271 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q12 q160) rfl
   have q272 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) q162 rfl
   let q273 := Cash.Proof.leaf ⟨8, 0, 0⟩ q160
   let q274 := Cash.Proof.leaf ⟨0, 8, 0⟩ q157
   have q275 := Cash.Proof.mulL _ _ _ _ _ _ q271 q272 (@Cash.Proof.aj ℝ q12 q273 q274)
   have q276 := @Cash.Proof.cLeaf ℝ q12 q157 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q277 := @Cash.Proof.right1 ℝ _ q273 q274 q268 Cash.Proof.z q273 q276 (@Cash.Proof.azr ℝ q12 q273)
   have q278 := @Cash.Proof.left0 ℝ _ q268 q267 (Cash.Proof.node q273 q274) q273 (Cash.Proof.node q273 q267) q277 (@Cash.Proof.aj ℝ q12 q273 q267)
   have q279 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q270 (Cash.Proof.heqMul _ _ _ q168 q275) q278
   have q280 := @Cash.Proof.aLeaf ℝ q12 q160 (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q281 := @Cash.Proof.cLeaf ℝ q12 q137 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q282 := @Cash.Proof.cLeaf ℝ q12 q135 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q283 := @Cash.Proof.both ℝ _ q138 q136 q261 q260 Cash.Proof.z Cash.Proof.z Cash.Proof.z q281 q282 (@Cash.Proof.azl ℝ q12 Cash.Proof.z)
   have q284 := @Cash.Proof.cLeaf ℝ q12 q149 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q285 := @Cash.Proof.cLeaf ℝ q12 q145 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q286 := @Cash.Proof.aLeaf ℝ q12 q144 (⟨0, 16, 0⟩) (⟨2, 0, 0⟩) (⟨0, 14, 0⟩) rfl
   let q287 := Cash.Proof.leaf ⟨0, 14, 0⟩ q144
   have q288 := Cash.Proof.both _ _ _ _ _ _ _ q285 q286 (@Cash.Proof.azl ℝ q12 q287)
   have q289 := Cash.Proof.both _ _ _ _ _ _ _ q284 q288 (@Cash.Proof.azl ℝ q12 q287)
   have q290 := Cash.Proof.both _ _ _ _ _ _ _ q289 q283 (@Cash.Proof.azr ℝ q12 q287)
   have q291 := Cash.Proof.both _ _ _ _ _ _ _ q280 q290 (@Cash.Proof.aj ℝ _ _ q287)
   have q294 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q12 q160) rfl
   have q296 := Grains.Proof.pos (⟨8, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q297 := @Cash.Proof.cLeaf ℝ q12 Cash.Proof.eps (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
   have q299 := fun (q1 : ¬Arm.spark A T + (m D * q2 + 2 * Shape.vol I) ≤ q5) => have q63 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q62 (@Cash.Proof.negLE ℝ _ _ q5 q1) :); have q95 := (Cash.Proof.hmul _ _ _ _ _ q63 (Grains.Proof.pos
     (⟨1, 0, 0⟩) _ q11 rfl) q94 :); have q128 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q95 (Cash.Proof.heqMul _ _ _ q114 q118) (Cash.Proof.both _ _ _ _ _ _ _ q124 q126 q127) :);
     have q159 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q128 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q25 rfl) (Cash.Proof.mulL _ _ _ _ _ _ q153 q155 q158) :); have q170 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q159 q169
     (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q157 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q292 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q170 q279 q291 :); have q293 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q29 q292 (@Cash.Proof.right1 ℝ _ _ q287 _ _ _
     (@Cash.Proof.cLeaf ℝ _ q144 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) :); have q295 := (Grains.Proof.reduce Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q11 rfl) q293 q294 :);
     (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q295 q296 q297) :)
   exact Classical.byContradiction q299)

end Loaded
end Arm
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
