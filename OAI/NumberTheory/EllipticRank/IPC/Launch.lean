-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.IPC.Floor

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

namespace Arm
variable {K I : Shape P.g} {a : Bundle P.W (K.prod I)}
  {A : D.Arm a} {T : D.Stage}

namespace Loaded
variable (h : A.Loaded T)
include h

lemma send {x} (hx : D.machine.Typed I x) (t r : ℝ) (p : 0 ≤ r) :
    (A.cut.foyer T).May (tap (D.machine.T A.f I x) (t-r))
      (tap x t + tap A.f.sym (r*m D)) ((|t| + r)*P.s.dust) := by
  have i := h.R.forward I h.small A.f _ hx t (-r) (A.cut.foyer T)
  rw [abs_neg,abs_of_nonneg p,show D.machine.delay * -r = r*m D by unfold m; ring] at i
  exact i

lemma launch (d r : ℝ) (p : 0 ≤ r) (q : 0 ≤ d+r) :
    (A.cut.foyer T).May
      (A.cut.freeze.dil r + (T.base A.x.box + tap A.out d))
      (T.base A.x.box + tap A.src d + tap A.img (d+r) +
        tap A.f.sym (r*m D) + tap A.p.sym (2*r)) ((d+5*r) * P.s.dust) := by
  let X := T.base A.x.box + tap A.src d + tap A.img (d+r) +
        tap A.f.sym (r*m D) + tap A.p.sym (2*r)
  have l : (A.cut.foyer T).May (tap A.y d) X ((d+r+r) * P.s.dust) := by
    have u := h.send h.type_img (d+r) r p
    rw [add_sub_cancel_right,abs_of_nonneg q] at u
    exact u.up (by unfold X; (set_option backward.isDefEq.respectTransparency false in
                              have qq1 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                              have qq2 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Arm.img A) (d + r))
                              have qq3 := Test.subright (Stage.base T (Draw.box A.x) + tap (Arm.src A) d) qq2
                              have qq4 := Test.subleft (tap (Seat.sym A.p) (2 * r)) (Test.subleft (tap (Seat.sym A.f) (r * m D)) qq3)
                              exact Test.both qq4 (@Test.subleft _ _ _ _ _ (@Test.subright _ _ _ _ _ (@le_refl _ _ _)))))

  have k : (A.cut.foyer T).May (tap A.z r) X ((2*r+r) * P.s.dust) := by
    have u := h.send h.type_p (2*r) r p
    rw [show 2*r-r=r by ring,abs_of_nonneg (by positivity : 0 ≤ 2*r)] at u
    exact u.up (by unfold X; (set_option backward.isDefEq.respectTransparency false in
                              have qq1 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                              have qq2 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.p) (2 * r))
                              have qq3 := Test.subright (Stage.base T (Draw.box A.x) + tap (Arm.src A) d + tap (Arm.img A) (d + r) + tap (Seat.sym A.f) (r * m D)) qq2
                              have qq4 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.f) (r * m D))
                              have qq5 := Test.subright (Stage.base T (Draw.box A.x) + tap (Arm.src A) d + tap (Arm.img A) (d + r)) qq4
                              exact Test.both qq3 (Test.subleft (tap (Seat.sym A.p) (2 * r)) qq5)))
  refine ((l.add k).keep.down ?_).mono (by linarith only)
  refine Test.both ?_ (Test.both (by unfold X; (set_option backward.isDefEq.respectTransparency false in
                                                have qq1 := @le_refl (Exact (Ω E)) Test.instPreorder (Stage.base T (Draw.box A.x))
                                                have qq2 := Test.subleft (tap (Arm.img A) (d + r)) (Test.subleft (tap (Arm.src A) d) qq1)
                                                have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                have qq4 := Test.subleft (tap (Seat.sym A.p) (2 * r)) (Test.subleft (tap (Seat.sym A.f) (r * m D)) qq2)
                                                exact Test.subleft (tap (Arm.y A) d + tap (Arm.z A) r) qq4))
    (tap_zip (tap_left (by unfold X; (set_option backward.isDefEq.respectTransparency false in
                                      have qq1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Arm.src A) d)
                                      have qq2 := Test.subleft (tap (Arm.img A) (d + r)) (Test.subright (Stage.base T (Draw.box A.x)) qq1)
                                      have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      have qq4 := Test.subleft (tap (Seat.sym A.p) (2 * r)) (Test.subleft (tap (Seat.sym A.f) (r * m D)) qq2)
                                      exact Test.subleft (tap (Arm.y A) d + tap (Arm.z A) r) qq4))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                         have qq1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Arm.y A) d)
                                                                                                         exact Test.subright X (Test.subleft (tap (Arm.z A) r) qq1)))))
  simp only [cut,tap,Test.add_dil,Test.exact_dil,mul_zero,mul_one]
  unfold X
  (focus (suffices qqq00 : (@LE.le ℝ _ (@OfNat.ofNat ℝ (nat_lit 0) (@Zero.toOfNat0 ℝ instMulZeroClassOfSemiring.toZero)) (d + r)) ∧ (r ≤ 2 * r) from (by
      obtain ⟨qqq0, qqq01⟩ := qqq00
      set_option backward.isDefEq.respectTransparency false in
      have qq1 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have qq2 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Arm.img A) (d + r))
      have qq3 := Test.subright (Stage.base T (Draw.box A.x) + tap (Arm.src A) d) qq2
      have qq4 := Test.subleft (tap (Seat.sym A.p) (2 * r)) (Test.subleft (tap (Seat.sym A.f) (r * m D)) qq3)
      have qq5 := Test.subleft (Test.exact d (Arm.y A) + Test.exact r (Arm.z A)) qq4
      have qq6 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.f) (r * m D))
      have qq7 := Test.subright (Stage.base T (Draw.box A.x) + tap (Arm.src A) d + tap (Arm.img A) (d + r)) qq6
      have qq8 := Test.subleft (Test.exact d (Arm.y A) + Test.exact r (Arm.z A)) (Test.subleft (tap (Seat.sym A.p) (2 * r)) qq7)
      have qq9 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.p) (2 * r))
      have qq10 := Test.subright (Stage.base T (Draw.box A.x) + tap (Arm.src A) d + tap (Arm.img A) (d + r) + tap (Seat.sym A.f) (r * m D)) qq9
      have qq11 := Test.subleft (Test.exact d (Arm.y A) + Test.exact r (Arm.z A)) qq10
      have qq12 := Test.both (Test.both (Test.subtap qq5 qqq0) qq8) (Test.subtap qq11 qqq01)
      exact Test.both qq12 (@Test.subright _ _ _ _ _ (@Test.subright _ _ _ _ _ (@le_refl _ _ _)))); refine ⟨?_, ?_⟩)) <;> linarith only [p,q]

/-- Pre price for a moved output. -/
lemma lift {d : ℝ} (j : |d| ≤ 1) :
    (A.cut.foyer T).Bid none (A.cut.freeze.dil 1 + (T.base A.x.box + tap A.out d))
      (d * wr a + we a + A.spark T + dues D I + (d+5*1) * P.s.dust) := by
  let X := T.base A.x.box + tap A.src d
  have k : T.τ.Knows X T.foot := .add (.le (T.base_le _)) (Live.tap (.le h.src) d)
  have l : T.τ.Live X A.img :=
    live_right (x := A.src) ((knows_tap (d := d)).mp (.le Test.snd_le))
  have g : T.τ.Good X := A.x.slide_good a h.g.toSafe h.sub d
  have u : T.τ.Live T.foot A.img := .le h.img
  have b := A.x.slide a h.g h.sub j

  change T.τ.Bid none X _ at b
  have b' : T.τ.p (X + tap A.img (d+1)) ≤ d*wr a + we a + A.spark T := by
    have t := b.extend (by simpa using k) h.g.good u
      (tap_right (a := A.src) (d := d) Test.snd_le) (d+1) (by linarith only)
    rw [show d+1-d=1 by ring,one_mul] at t
    exact t.cold (g.tap l _)
  refine (((h.boot (g.tap l _) _ _).use (h.launch d 1 zero_le_one
    (by linarith only [(abs_le.mp j).1])) le_rfl).down Test.snd_le).mono ?_
  unfold dues
  linarith only [b']

lemma linear : (A.cut.post T).Linear A.head.ticket := by
  intro d j
  have f := h.feasible
  have g := (f.safe h.g.toSafe).slide (A.cut.mint T (Finset.mem_singleton_self _)) d
  rw [Stage.slide,show {A.head.ticket} = A.cut.give from rfl,f.base] at g ⊢
  change _ ≤ d * wr a + (we a + purse (P := P) K I)
  refine (Cut.secant (h.lift j) g).trans ?_
  unfold purse
  rw [Shape.vol_prod]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
   let q3 := d * wr a + we a + Arm.spark A T + dues D I + (d + 5 * 1) * Scale.dust P.s
   let q4 := Cut.charge (cut A) T
   let q5 : ℝ := Nat.cast P.s.G
   let q6 := Shape.vol K + Shape.vol I
   let q7 := we a + q5 * Scale.fee P.s q6
   have q8 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q9 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q8
   have q10 := Grains.Proof.lower _ _ _ q9 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q11 := Grains.Proof.lower _ _ _ q10 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q12 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q13 := Grains.Proof.pre_pos _ 63 _ (Grains.Proof.lower _ _ _ q11 q12) Grains.Proof.eps_pos
   let q14 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q14) (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
   let q16 := Cash.Proof.pre (Shape.vol K) 1 Cash.Proof.eps
   have q17 := @Cash.Proof.azr ℝ q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16)
   have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 (Shape.vol K)) q15 q17
   have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 (@Shape.vol_nonneg P.g K)
   have q20 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q21 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q11 q12) (Grains.Proof.head _ _ _ _ q20)
   have q22 := Grains.Proof.lower _ _ _ q21 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail q5 _ 64 _ q20))
   have q23 := Grains.Proof.lower _ _ _ q22 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q5 _ 64 _ q20)))
   have q24 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q5 _ 64 _ q20)))
   have q25 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q5 _ 64 _ q20)))
   have q26 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q23 q24) (Grains.Proof.head _ _ _ _ q25)
   have q27 := Grains.Proof.pre_pos _ 1 _ q26 Grains.Proof.eps_pos
   let q28 := Scale.H P.s
   have q29 := Cash.Proof.preR q28 _ _ _ 1 (@Cash.Proof.epsR ℝ q14 q16)
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
   have q31 := Cash.Proof.hmul _ _ _ _ _ q19 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q27 rfl) q30
   have q32 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ q11 q12) Grains.Proof.eps_pos
   let q33 := Cash.Proof.pre (Shape.vol I) 1 Cash.Proof.eps
   have q34 := @Cash.Proof.azr ℝ q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ q33)
   have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 (Shape.vol I)) q15 q34
   have q36 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q35 (@Shape.vol_nonneg P.g I)
   have q37 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q23 q24) (Grains.Proof.head _ _ _ _ q25) 1 1 _ 0 _ _ (Grains.Proof.nil q28) rfl
   let q38 := Cash.Proof.pre q28 1 Cash.Proof.eps
   have q39 := Grains.Proof.step _ _ _ q23 q24 0 0 _ 0 q38 q38 q37 rfl
   have q40 := Grains.Proof.step _ _ _ q22 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q5 _ 64 _ q20))) 0 0 _ 0 q38 q38 q39 rfl
   have q41 := Grains.Proof.step _ _ _ q21 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail q5 _ 64 _ q20)) 0 0 _ 0 q38 q38 q40 rfl
   have q42 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q11 q12) (Grains.Proof.head _ _ _ _ q20) 0 0 _ 0 q38 q38 q41 rfl
   have q43 := Grains.Proof.step _ _ _ q11 q12 0 1 _ 1 q38 q38 q42 rfl
   let q44 := Cash.Proof.pre q5 1 q38
   have q45 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 32 q38 q44 q43 rfl
   have q46 := Grains.Proof.step _ _ _ q9 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1024 q38 q44 q45 rfl
   have q47 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q8 0 0 _ 1024 q38 q44 q46 rfl
   let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
   have q49 := Grains.Proof.repay 1000000 1024 13 q38 q44 (Cash.Proof.node q48 (Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q38)) (Grains.Proof.b_one 1000000 rfl) q47 rfl
     (@Cash.Proof.ajs ℝ _ _ _)
   have q50 := @Cash.Proof.hpos ℝ q14 (⟨1, 0, 62499999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 62499999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 62499999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@Cash.Proof.epsR ℝ q14 q44) rfl
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 62499999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 16, 0⟩)
     (@Cash.Proof.epsR ℝ q14 q38) rfl
   have q53 := @Cash.Proof.aj ℝ q14 (Cash.Proof.leaf ⟨1, 0, 62499999999999999999999999999999999999999999999999999999999999999999999999999⟩ q44) (Cash.Proof.leaf ⟨0, 16, 0⟩ q38)
   have q54 := Cash.Proof.hmul _ _ _ _ _ q49 q50 (Cash.Proof.mulL _ _ _ _ _ _ q51 q52 q53)
   have q55 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ q11 q12) q27
   have q56 := Grains.Proof.pos (⟨62499999999999999999999999999999999999999999999999999999999999999999999999999, 0, 62499999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q55 rfl
   have q57 := @Cash.Proof.aLeaf ℝ q14 q44 (⟨1, 0, 62499999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨62499999999999999999999999999999999999999999999999999999999999999999999999999, 0, 62499999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q58 := @Cash.Proof.aj ℝ q14 q48 (Cash.Proof.leaf ⟨0, 16, 0⟩ q38)
   have q59 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q54 q56 (Cash.Proof.left0 _ _ _ _ _ q57 q58)
   have q60 := Cash.Proof.preR q28 _ _ _ 1 (@Cash.Proof.epsR ℝ q14 q33)
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q5 _ _ _ 1 q60) (@Eq.refl Bool true)
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) q60 rfl
   let q63 := Cash.Proof.pre q28 1 q33
   let q64 := Cash.Proof.pre q5 1 q63
   have q65 := @Cash.Proof.aj ℝ q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ q64) (Cash.Proof.leaf ⟨0, 16, 0⟩ q63)
   have q66 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q36 q59 (Cash.Proof.mulR _ _ _ _ _ _ q61 q62 q65)
   have q67 := @Cash.Proof.epsL ℝ q14 (Cash.Proof.pre (wr a) 1 Cash.Proof.eps)
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d _ _ _ 1 q67) rfl
   have q69 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 d) (@Cash.Proof.normAtom ℝ q14 (wr a)) q68
   have q70 := Cash.Proof.normAdd _ _ _ _ _ q69 (@Cash.Proof.normAtom ℝ q14 (we a)) (@Cash.Proof.ajs ℝ _ _ _)
   have q71 := Cash.Proof.normAdd _ _ _ _ _ q70 (@Cash.Proof.normAtom ℝ q14 (Arm.spark A T)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q72 := Cash.Proof.normAdd _ _ _ _ _ q71 (@Cash.Proof.normAtom ℝ q14 (dues D I)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps) rfl
   have q74 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q14 5) (@Cash.Proof.normOne ℝ q14) q73
   let q75 := Cash.Proof.pre d 1 Cash.Proof.eps
   have q76 := @Cash.Proof.ajs ℝ q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ q75) (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
   have q77 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 d) q74 q76
   let q78 := Cash.Proof.pre q28⁻¹ 1 Cash.Proof.eps
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsL ℝ q14 q78) rfl
   have q80 := Cash.Proof.preL d _ _ _ 1 (@Cash.Proof.epsL ℝ q14 q78)
   have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q80 rfl
   let q82 := Cash.Proof.leaf ⟨5, 0, 0⟩ q78
   let q83 := Cash.Proof.pre d 1 q78
   let q84 := Cash.Proof.leaf ⟨1, 0, 0⟩ q83
   have q85 := Cash.Proof.mulL _ _ _ _ _ _ q79 q81 (@Cash.Proof.ajs ℝ q14 q82 q84)
   have q86 := Cash.Proof.normMul _ _ _ _ _ q77 (@Cash.Proof.normAtom ℝ q14 (q28⁻¹)) q85
   have q87 := Cash.Proof.normAdd _ _ _ _ _ q72 q86 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q84 q82 _ _ _ (@Cash.Proof.aj ℝ _ _ q82) (@Cash.Proof.aj ℝ _ q84 _)) (@Cash.Proof.aj ℝ _ _ _))
   let q88 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q89 := @Cash.Proof.cLeaf ℝ q14 q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q14 q88) rfl
   have q91 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q14) (@Cash.Proof.normAtom ℝ q14 q4) q90
   have q92 := Cash.Proof.normSub q3 _ _ _ _ q87 (Cash.Proof.normNeg _ _ _ q91 q89) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   let q93 := q5 ^ 64
   let q94 := Cash.Proof.pre q93⁻¹ 1 Cash.Proof.eps
   have q95 := Cash.Proof.preL (Shape.vol I) _ _ _ 1 (@Cash.Proof.epsL ℝ q14 q94)
   have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q95 (@Eq.refl Bool true)
   have q97 := Cash.Proof.preL (Shape.vol K) _ _ _ 1 (@Cash.Proof.epsL ℝ q14 q94)
   have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 (@Eq.refl Bool true)
   let q99 := Cash.Proof.pre (Shape.vol I) 1 q94
   let q100 := Cash.Proof.pre (Shape.vol K) 1 q94
   have q101 := @Cash.Proof.ajs ℝ q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ q99) (Cash.Proof.leaf ⟨1, 0, 0⟩ q100)
   have q102 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 (Shape.vol K)) (@Cash.Proof.normAtom ℝ q14 (Shape.vol I)) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ _ _)
     (Cash.Proof.mulL _ _ _ _ _ _ q96 q98 q101)
   have q103 := Eq.trans (@Cash.Rules.div_rule ℝ q14 q6 q93) q102
   have q104 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 (q28⁻¹)) q103 (@Cash.Proof.ajs ℝ _ _ _)
   have q105 := @Cash.Proof.preL ℝ _ q5 Cash.Proof.eps q100 q100 1 (@Cash.Proof.epsL ℝ q14 q100)
   have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 (@Eq.refl Bool true)
   have q107 := @Cash.Proof.preL ℝ _ q5 Cash.Proof.eps q99 q99 1 (@Cash.Proof.epsL ℝ q14 q99)
   have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q107 (@Eq.refl Bool true)
   let q109 := Cash.Proof.pre q5 1 q100
   let q110 := Cash.Proof.leaf ⟨1, 0, 0⟩ q109
   let q111 := Cash.Proof.pre q5 1 q99
   let q112 := Cash.Proof.leaf ⟨1, 0, 0⟩ q111
   have q113 := Cash.Proof.mulR _ _ _ _ _ _ q106 q108 (@Cash.Proof.ajs ℝ q14 q110 q112)
   have q114 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q14 q78)
   have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q114 rfl
   let q116 := Cash.Proof.pre q5 1 q78
   have q117 := @Cash.Proof.ajs ℝ q14 (Cash.Proof.node q112 q110) (Cash.Proof.leaf ⟨1, 0, 0⟩ q116)
   have q118 := Cash.Proof.normMul _ (Scale.dust P.s + q6 / q93) _ _ _ (@Cash.Proof.normAtom ℝ q14 q5) q104 (Cash.Proof.mulR _ _ _ _ _ _ q113 q115 q117)
   have q119 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 (we a)) q118 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q120 := Cash.Proof.normAdd _ q7 _ _ _ q69 q119 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q112 q110 _ _ _ (@Cash.Proof.aj ℝ _ _ q110) (@Cash.Proof.aj ℝ _ q112 _)) (@Cash.Proof.aj ℝ _ _ _))
   have q121 := @Cash.Proof.cLeaf ℝ q14 q116 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q122 := @Cash.Proof.cLeaf ℝ q14 (Cash.Proof.pre (we a) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q123 := Cash.Proof.leaf ⟨0, 1, 0⟩ q116
   have q124 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q116) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (we a) 1 Cash.Proof.eps)) q123 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
     (we a) 1 Cash.Proof.eps)) Cash.Proof.z Cash.Proof.z Cash.Proof.z q121 q122 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
   have q125 := @Cash.Proof.cLeaf ℝ q14 q111 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q126 := @Cash.Proof.cLeaf ℝ q14 (Cash.Proof.pre d 1 (Cash.Proof.pre (wr a) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q127 := @Cash.Proof.cLeaf ℝ q14 q109 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q128 := Cash.Proof.leaf ⟨0, 1, 0⟩ q109
   have q129 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 (Cash.Proof.pre (wr a) 1 Cash.Proof.eps))) q110 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre d 1 (Cash.Proof.pre
     (wr a) 1 Cash.Proof.eps))) q128 Cash.Proof.z Cash.Proof.z Cash.Proof.z q126 q127 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
   have q130 := Cash.Proof.both _ _ _ _ _ _ _ q125 q129 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
   have q131 := Cash.Proof.both _ _ _ _ _ _ _ q124 q130 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
   let q132 := Cash.Proof.pre (Arm.spark A T) 1 Cash.Proof.eps
   let q133 := Cash.Proof.pre (dues D I) 1 Cash.Proof.eps
   let q134 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q132) (Cash.Proof.leaf ⟨1, 0, 0⟩ q133)
   have q135 := Cash.Proof.left0 _ _ _ _ _ q126 (@Cash.Proof.azl ℝ q14 q134)
   have q136 := Cash.Proof.right0 _ _ _ _ _ q135 (@Cash.Proof.aj ℝ q14 q134 q128)
   let q137 := Cash.Proof.node q134 q128
   have q138 := Cash.Proof.left0 _ _ _ _ _ q136 (@Cash.Proof.aj ℝ q14 q137 q82)
   let q139 := Cash.Proof.leaf ⟨0, 1, 0⟩ q111
   let q140 := Cash.Proof.node q139 q84
   let q141 := Cash.Proof.node q137 q82
   have q142 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q14 q84 q139) q138 (@Cash.Proof.aj ℝ q14 q140 q141)
   have q143 := @Cash.Proof.right1 ℝ _ q123 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (we a) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (we a) 1 Cash.Proof.eps)) Cash.Proof.z q123 q122 (@Cash.Proof.azr ℝ q14 q123)
   let q144 := Cash.Proof.leaf ⟨0, 1, 0⟩ q88
   have q145 := Cash.Proof.left1 _ _ _ _ _ q143 (@Cash.Proof.aj ℝ q14 q144 q123)
   have q146 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q144 q123) (Cash.Proof.node q140 q141)
   have q147 := Cash.Proof.normSub _ _ _ _ _ q92 (Cash.Proof.normNeg _ _ _ q120 q131) (Cash.Proof.both _ _ _ _ _ _ _ q145 q142 q146)
   have q149 := Grains.Proof.pre_pos _ 64 _ (Grains.Proof.lower _ _ _ q11 q12) Grains.Proof.eps_pos
   have q150 := Cash.Proof.preR q5 _ _ _ 64 (@Cash.Proof.epsR ℝ q14 q88)
   have q151 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q150 rfl
   have q152 := Cash.Proof.preB q5 _ _ _ 1 64 (@Cash.Proof.epsR ℝ q14 q78)
   have q153 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q152 rfl
   let q154 := Cash.Proof.pre q5 64 q88
   let q155 := Cash.Proof.leaf ⟨0, 1, 0⟩ q154
   let q156 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q5 65 q78)
   have q157 := Cash.Proof.mulL _ _ _ _ _ _ q151 q153 (@Cash.Proof.aj ℝ q14 q155 q156)
   have q158 := @Cash.Proof.preB ℝ _ q5 q99 Cash.Proof.eps q99 1 64 (@Cash.Proof.epsR ℝ q14 q99)
   have q159 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q158 (@Eq.refl Bool true)
   have q160 := @Cash.Proof.preR ℝ _ q5 q83 Cash.Proof.eps q83 64 (@Cash.Proof.epsR ℝ q14 q83)
   have q161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q160 (@Eq.refl Bool true)
   let q162 := Cash.Proof.pre q5 65 q99
   let q163 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 64 q83)
   have q164 := @Cash.Proof.aj ℝ q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ q162) q163
   have q165 := Cash.Proof.preR q5 _ _ _ 64 (@Cash.Proof.epsR ℝ q14 q132)
   have q166 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q165 rfl
   have q167 := Cash.Proof.preR q5 _ _ _ 64 (@Cash.Proof.epsR ℝ q14 q133)
   have q168 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q167 rfl
   let q169 := Cash.Proof.pre q5 64 q132
   let q170 := Cash.Proof.leaf ⟨1, 0, 0⟩ q169
   let q171 := Cash.Proof.pre q5 64 q133
   let q172 := Cash.Proof.leaf ⟨1, 0, 0⟩ q171
   have q173 := Cash.Proof.mulL _ _ _ _ _ _ q166 q168 (@Cash.Proof.aj ℝ q14 q170 q172)
   have q174 := @Cash.Proof.preB ℝ _ q5 q100 Cash.Proof.eps q100 1 64 (@Cash.Proof.epsR ℝ q14 q100)
   have q175 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q174 (@Eq.refl Bool true)
   let q176 := Cash.Proof.node q170 q172
   let q177 := Cash.Proof.pre q5 65 q100
   let q178 := Cash.Proof.leaf ⟨0, 1, 0⟩ q177
   have q179 := Cash.Proof.mulL _ _ _ _ _ _ q173 q175 (@Cash.Proof.aj ℝ q14 q176 q178)
   have q180 := Cash.Proof.preR q5 _ _ _ 64 (@Cash.Proof.epsR ℝ q14 q78)
   have q181 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) q180 rfl
   let q182 := Cash.Proof.pre q5 64 q78
   let q183 := Cash.Proof.leaf ⟨5, 0, 0⟩ q182
   have q184 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q176 q178) q183
   have q185 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q159 q161 q164) (Cash.Proof.mulL _ _ _ _ _ _ q179 q181 q184) (@Cash.Proof.aj ℝ _ _ _)
   have q186 := Cash.Proof.mulL _ _ _ _ _ _ q157 q185 (@Cash.Proof.aj ℝ _ _ _)
   have q188 := Cash.Proof.preB q5 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps)
   have q189 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q188 rfl
   have q190 := Cash.Proof.preB q5 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps)
   have q191 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q190 rfl
   have q192 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ q5 _ (@Cash.Proof.normAtom ℝ q14 q5)) q191
   have q193 := Cash.Proof.preB q5 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps)
   have q194 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q193 rfl
   have q195 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q192 q189) q194
   have q196 := Cash.Proof.preB q5 _ _ _ 8 8 (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps)
   have q197 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q196 rfl
   have q198 := Cash.Proof.preB q5 _ _ _ 16 16 (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps)
   have q199 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q198 rfl
   have q200 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q195 q197) q199
   have q201 := Cash.Proof.preB q5 _ _ _ 32 32 (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps)
   have q202 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q201 rfl
   have q203 := Cash.Proof.preL q5 _ _ _ 64 (@Cash.Proof.epsL ℝ q14 q94)
   have q204 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q203 rfl
   have q205 := @Cash.Proof.ajs ℝ q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 64 q94)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q206 := Grains.Proof.invert _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q200 q202) (@Cash.Proof.normAtom ℝ q14 (q93⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q149 rfl) q204 q205
   have q207 := @Cash.Proof.preR ℝ _ (Shape.vol K) q94 Cash.Proof.eps q94 1 (@Cash.Proof.epsR ℝ q14 q94)
   have q208 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preB ℝ _ q5 q94 q16 q100 64 1 q207) (@Eq.refl Bool true)
   have q209 := Cash.Proof.preR (Shape.vol I) _ _ _ 1 (@Cash.Proof.epsR ℝ q14 q94)
   have q210 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preB ℝ _ q5 q94 q33 q99 64 1 q209) (@Eq.refl Bool true)
   let q211 := Cash.Proof.leaf ⟨1, 0, 0⟩ q177
   let q212 := Cash.Proof.leaf ⟨1, 0, 0⟩ q162
   have q213 := Cash.Proof.mulR _ _ _ _ _ _ q208 q210 (@Cash.Proof.ajs ℝ q14 q211 q212)
   let q214 := Cash.Proof.pre q5 1 q16
   have q215 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q14 q214) (@Eq.refl Bool true)
   let q216 := Cash.Proof.pre q5 1 q33
   have q217 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q14 q216) (@Eq.refl Bool true)
   let q218 := Cash.Proof.leaf ⟨0, 1, 0⟩ q214
   let q219 := Cash.Proof.leaf ⟨0, 1, 0⟩ q216
   have q220 := Cash.Proof.mulR _ _ _ _ _ _ q215 q217 (@Cash.Proof.aj ℝ q14 q218 q219)
   have q221 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q212 q218) (Cash.Proof.node q211 q219)
   have q222 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q14 q218 q212) (@Cash.Proof.ajs ℝ q14 q219 q211) q221
   have q223 := Cash.Proof.heqMul _ _ _ q206 (Cash.Proof.mulL _ _ _ _ _ _ q220 q213 q222)
   have q224 := @Cash.Proof.cLeaf ℝ q14 q177 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q225 := @Cash.Proof.right0 ℝ _ q211 q219 q178 Cash.Proof.z q219 q224 (@Cash.Proof.azl ℝ q14 q219)
   let q226 := Cash.Proof.node q176 q219
   have q227 := @Cash.Proof.left1 ℝ _ q176 q178 (Cash.Proof.node q211 q219) q219 q226 q225 (@Cash.Proof.aj ℝ q14 q176 q219)
   have q228 := Cash.Proof.left0 _ _ _ _ _ q227 (@Cash.Proof.aj ℝ q14 q226 q183)
   have q229 := @Cash.Proof.cLeaf ℝ q14 q162 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q230 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q162) q163 q212 Cash.Proof.z q163 q229 (@Cash.Proof.azl ℝ q14 q163)
   have q231 := Cash.Proof.right0 _ _ _ _ _ q230 (@Cash.Proof.aj ℝ q14 q163 q218)
   let q232 := Cash.Proof.node q163 q218
   let q233 := Cash.Proof.node q226 q183
   have q234 := Cash.Proof.both _ _ _ _ _ _ _ q231 q228 (@Cash.Proof.aj ℝ q14 q232 q233)
   have q235 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q155 q156) (Cash.Proof.node q232 q233)
   have q237 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ q5 q88 q38 _ 64 (@Cash.Proof.preR ℝ _ q28 q88 _ q88 1 (@Cash.Proof.epsR ℝ q14 q88))) rfl
   have q238 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ q5 q78 q38 _ 65 (@Cash.Proof.preR ℝ _ q28 q78 _ q78 1 (@Cash.Proof.epsR ℝ q14 q78))) rfl
   let q239 := Cash.Proof.pre q28 1 q88
   let q240 := Cash.Proof.pre q5 64 q239
   let q241 := Cash.Proof.leaf ⟨0, 1, 0⟩ q240
   let q242 := Cash.Proof.pre q28 1 q78
   let q243 := Cash.Proof.pre q5 65 q242
   have q244 := @Cash.Proof.aj ℝ q14 q241 (Cash.Proof.leaf ⟨0, 1, 0⟩ q243)
   have q245 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q5 q83 q38 _ 64 (@Cash.Proof.preR ℝ _ q28 q83 _ q83 1 (@Cash.Proof.epsR ℝ q14 q83))) rfl
   have q246 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ q5 q16 q38 _ 1 q29) rfl
   let q247 := Cash.Proof.pre q5 64 (Cash.Proof.pre q28 1 q83)
   let q248 := Cash.Proof.pre q28 1 q16
   let q249 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q5 1 q248)
   have q250 := @Cash.Proof.ajs ℝ q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ q247) q249
   have q251 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q5 q132 q38 _ 64 (@Cash.Proof.preR ℝ _ q28 q132 _ q132 1 (@Cash.Proof.epsR ℝ q14 q132))) rfl
   have q252 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q5 q133 q38 _ 64 (@Cash.Proof.preR ℝ _ q28 q133 _ q133 1 (@Cash.Proof.epsR ℝ q14 q133))) rfl
   let q253 := Cash.Proof.pre q28 1 q132
   let q254 := Cash.Proof.pre q5 64 q253
   let q255 := Cash.Proof.leaf ⟨1, 0, 0⟩ q254
   let q256 := Cash.Proof.pre q28 1 q133
   let q257 := Cash.Proof.pre q5 64 q256
   let q258 := Cash.Proof.leaf ⟨1, 0, 0⟩ q257
   have q259 := Cash.Proof.mulL _ _ _ _ _ _ q251 q252 (@Cash.Proof.ajs ℝ q14 q255 q258)
   have q260 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q5 _ _ _ 1 q60) rfl
   let q261 := Cash.Proof.node q258 q255
   let q262 := Cash.Proof.leaf ⟨0, 1, 0⟩ q64
   have q263 := Cash.Proof.mulL _ _ _ _ _ _ q259 q260 (@Cash.Proof.aj ℝ q14 q261 q262)
   have q264 := Cash.Proof.preR q28 _ _ _ 1 (@Cash.Proof.epsR ℝ q14 q78)
   have q265 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (Cash.Proof.preL q5 _ _ _ 64 q264) rfl
   let q266 := Cash.Proof.pre q5 64 q242
   have q267 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q261 q262) (Cash.Proof.leaf ⟨5, 0, 0⟩ q266)
   have q268 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q245 q246 q250) (Cash.Proof.mulL _ _ _ _ _ _ q263 q265 q267) (@Cash.Proof.ajs ℝ _ _ _)
   have q269 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q237 q238 q244) q268 (@Cash.Proof.ajs ℝ _ _ _)
   let q271 := Cash.Proof.pre q5 64 Cash.Proof.eps
   have q272 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 5, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsL ℝ q14 q271) rfl
   have q273 := @Cash.Proof.preR ℝ _ q5 q242 Cash.Proof.eps q242 64 (@Cash.Proof.epsR ℝ q14 q242)
   have q274 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5, 0⟩) (⟨0, 5, 0⟩) q273 (@Eq.refl Bool true)
   let q275 := Cash.Proof.leaf ⟨5, 0, 0⟩ q271
   let q276 := Cash.Proof.leaf ⟨0, 5, 0⟩ q266
   have q277 := Cash.Proof.mulL _ _ _ _ _ _ q272 q274 (@Cash.Proof.aj ℝ q14 q275 q276)
   have q278 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preR ℝ _ q5 q242 q75 _ 64 (@Cash.Proof.preL ℝ _ q28 q78 q75 q83 1 (@Cash.Proof.preR ℝ _ d q78 _ q78 1 (@Cash.Proof.epsR ℝ q14 q78)))) rfl
   let q279 := Cash.Proof.pre q5 64 q75
   have q280 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q14 q279) (@Eq.refl Bool true)
   let q281 := Cash.Proof.leaf ⟨1, 0, 0⟩ q279
   let q282 := Cash.Proof.leaf ⟨0, 1, 0⟩ q247
   have q283 := Cash.Proof.mulL _ _ _ _ _ _ q280 q278 (@Cash.Proof.aj ℝ q14 q281 q282)
   have q284 := Cash.Proof.mulR _ _ _ _ _ _ q277 q283 (@Cash.Proof.aj ℝ _ _ _)
   have q285 := @Cash.Proof.epsL ℝ q14 (Cash.Proof.pre q5 65 Cash.Proof.eps)
   have q286 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q285 rfl
   have q287 := Cash.Proof.preR q5 _ _ _ 65 (@Cash.Proof.epsR ℝ q14 q242)
   have q288 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q287 rfl
   let q289 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q5 65 Cash.Proof.eps)
   let q290 := Cash.Proof.leaf ⟨1, 0, 0⟩ q243
   have q291 := Cash.Proof.mulL _ _ _ _ _ _ q286 q288 (@Cash.Proof.ajs ℝ q14 q289 q290)
   have q292 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node (Cash.Proof.node q275 q276) (Cash.Proof.node q281 q282)) (Cash.Proof.node q290 q289)
   have q293 := Cash.Proof.preL q28 _ _ _ 1 (@Cash.Proof.epsL ℝ q14 q78)
   have q294 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q293 rfl
   have q295 := @Cash.Proof.ajs ℝ q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ q242) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q296 := Grains.Proof.invert _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 q28) (@Cash.Proof.normAtom ℝ q14 (q28⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q27 rfl) q294 q295
   have q297 := Cash.Proof.heqMul _ _ _ q296 (Cash.Proof.mulR _ _ _ _ _ _ q284 q291 q292)
   have q298 := @Cash.Proof.cLeaf ℝ q14 q266 (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
   let q299 := Cash.Proof.node q275 q261
   have q300 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q14 q261 q275) (@Cash.Proof.aj ℝ q14 q299 q262)
   let q301 := Cash.Proof.node q299 q262
   have q302 := Cash.Proof.both _ _ _ _ _ _ _ q300 q298 (@Cash.Proof.azr ℝ q14 q301)
   have q303 := @Cash.Proof.cLeaf ℝ q14 q247 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q304 := Cash.Proof.node q281 q249
   have q305 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q14 q249 q281) q303 (@Cash.Proof.azr ℝ q14 q304)
   have q306 := Cash.Proof.both _ _ _ _ _ _ _ q302 q305 (@Cash.Proof.aj ℝ q14 q301 q304)
   have q307 := @Cash.Proof.cLeaf ℝ q14 q243 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q308 := @Cash.Proof.left1 ℝ _ q241 (Cash.Proof.leaf ⟨0, 1, 0⟩ q243) q290 Cash.Proof.z q241 q307 (@Cash.Proof.azr ℝ q14 q241)
   have q309 := Cash.Proof.right0 _ _ _ _ _ q308 (@Cash.Proof.aj ℝ q14 q241 q289)
   have q310 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q301 q304) (Cash.Proof.node q241 q289)
   have q312 := Cash.Proof.preB q5 _ _ _ 1 64 (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps)
   have q313 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q312 rfl
   have q314 := @Cash.Proof.preB ℝ _ q5 Cash.Proof.eps q239 q239 1 63 (@Cash.Proof.epsL ℝ q14 q239)
   have q315 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q314 (@Eq.refl Bool true)
   have q316 := Cash.Proof.mulR _ _ _ _ _ _ q313 q315 (@Cash.Proof.ajs ℝ q14 q289 q241)
   have q317 := @Cash.Proof.preL ℝ _ q5 Cash.Proof.eps q63 q63 1 (@Cash.Proof.epsL ℝ q14 q63)
   have q318 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q317 (@Eq.refl Bool true)
   have q319 := Cash.Proof.preB q5 _ _ _ 1 63 (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps)
   have q320 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) q319 rfl
   have q321 := @Cash.Proof.preB ℝ _ q5 Cash.Proof.eps q253 q253 1 63 (@Cash.Proof.epsL ℝ q14 q253)
   have q322 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q321 (@Eq.refl Bool true)
   have q323 := @Cash.Proof.preB ℝ _ q5 Cash.Proof.eps q256 q256 1 63 (@Cash.Proof.epsL ℝ q14 q256)
   have q324 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q323 (@Eq.refl Bool true)
   have q325 := Cash.Proof.mulR _ _ _ _ _ _ q322 q324 (@Cash.Proof.ajs ℝ q14 q255 q258)
   have q326 := Cash.Proof.mulR _ _ _ _ _ _ q320 q325 (@Cash.Proof.aj ℝ q14 q275 q261)
   let q327 := Cash.Proof.pre q5 1 Cash.Proof.eps
   let q328 := Cash.Proof.leaf ⟨1, 0, 0⟩ q327
   have q329 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q63) (Cash.Proof.node (Cash.Proof.leaf ⟨5, 0, 0⟩ (Cash.Proof.pre q5 63 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 63 q253))
     (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 63 q256)))) q328 q262 q299 q301 q318 q326 (@Cash.Proof.ajs ℝ q14 q262 q299)
   have q330 := @Cash.Proof.preL ℝ _ q5 Cash.Proof.eps q248 q248 1 (@Cash.Proof.epsL ℝ q14 q248)
   have q331 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q330 (@Eq.refl Bool true)
   have q332 := Cash.Proof.preB q5 _ _ _ 1 63 (@Cash.Proof.epsL ℝ q14 q75)
   have q333 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q332 rfl
   have q334 := Cash.Proof.mulR _ _ _ _ _ _ q331 q333 (@Cash.Proof.ajs ℝ q14 q249 q281)
   have q335 := Cash.Proof.mulR _ _ _ _ _ _ q329 q334 (@Cash.Proof.aj ℝ q14 q301 q304)
   have q336 := Cash.Proof.mulR _ _ _ _ _ _ q316 q335 (@Cash.Proof.ajs ℝ _ _ _)
   have q338 := Cash.Proof.preB q5 _ _ _ 64 64 (@Cash.Proof.epsL ℝ q14 q38)
   have q339 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q338 rfl
   have q340 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preB ℝ _ q5 q239 q38 _ 63 64 (@Cash.Proof.preB ℝ _ q28 q88 _ q88 1 1 (@Cash.Proof.epsR ℝ q14 q88))) rfl
   let q341 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q5 128 q38)
   let q342 := Cash.Proof.pre q5 127 (Cash.Proof.pre q28 2 q88)
   have q343 := @Cash.Proof.ajs ℝ q14 q341 (Cash.Proof.leaf ⟨0, 1, 0⟩ q342)
   have q344 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preB ℝ _ q5 q253 q38 _ 63 64 (@Cash.Proof.preB ℝ _ q28 q132 _ q132 1 1 (@Cash.Proof.epsR ℝ q14 q132))) rfl
   have q345 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preB ℝ _ q5 q256 q38 _ 63 64 (@Cash.Proof.preB ℝ _ q28 q133 _ q133 1 1 (@Cash.Proof.epsR ℝ q14 q133))) rfl
   let q346 := Cash.Proof.pre q5 127 (Cash.Proof.pre q28 2 q132)
   let q347 := Cash.Proof.leaf ⟨1, 0, 0⟩ q346
   let q348 := Cash.Proof.pre q5 127 (Cash.Proof.pre q28 2 q133)
   let q349 := Cash.Proof.leaf ⟨1, 0, 0⟩ q348
   have q350 := Cash.Proof.mulL _ _ _ _ _ _ q344 q345 (@Cash.Proof.aj ℝ q14 q347 q349)
   have q351 := Cash.Proof.preB q5 _ _ _ 63 64 (@Cash.Proof.epsL ℝ q14 q38)
   have q352 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) q351 rfl
   let q353 := Cash.Proof.pre q5 127 q38
   let q354 := Cash.Proof.leaf ⟨5, 0, 0⟩ q353
   let q355 := Cash.Proof.node q347 q349
   have q356 := Cash.Proof.mulL _ _ _ _ _ _ q352 q350 (@Cash.Proof.aj ℝ q14 q354 q355)
   have q357 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preR ℝ _ q5 q63 q38 _ 64 (@Cash.Proof.preB ℝ _ q28 q33 _ q33 1 1 (@Cash.Proof.epsR ℝ q14 q33))) rfl
   let q358 := Cash.Proof.pre q28 2 q33
   let q359 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q5 64 q358)
   have q360 := @Cash.Proof.ajs ℝ q14 q359 (Cash.Proof.node q354 q355)
   have q361 := Cash.Proof.preR q28 _ _ _ 1 (@Cash.Proof.epsR ℝ q14 q75)
   have q362 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q5 _ _ _ 63 64 q361) rfl
   have q363 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preR ℝ _ q5 q248 q38 _ 64 (@Cash.Proof.preB ℝ _ q28 q16 _ q16 1 1 (@Cash.Proof.epsR ℝ q14 q16))) rfl
   let q364 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q5 64 (Cash.Proof.pre q28 2 q16))
   let q365 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 127 (Cash.Proof.pre q28 1 q75))
   have q366 := Cash.Proof.mulL _ _ _ _ _ _ q363 q362 (@Cash.Proof.aj ℝ q14 q364 q365)
   have q367 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q357 q356 q360) q366 (@Cash.Proof.ajs ℝ _ _ _)
   have q368 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q339 q340 q343) q367 (@Cash.Proof.ajs ℝ _ _ _)
   have q369 := Grains.Proof.pre_pos _ 64 _ (Grains.Proof.lower _ _ _ q11 q12) q27
   have q371 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 (q28⁻¹)) (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ _ _ q93) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 (Shape.vol I)) (@Cash.Proof.normAtom ℝ q14
     (q93⁻¹)) q96)) (@Cash.Proof.ajs ℝ _ _ _)
   have q372 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q14 q99) rfl
   have q373 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q14 q78) rfl
   let q374 := Cash.Proof.leaf ⟨16, 0, 0⟩ q99
   let q375 := Cash.Proof.leaf ⟨16, 0, 0⟩ q78
   have q376 := Cash.Proof.mulR _ _ _ _ _ _ q372 q373 (@Cash.Proof.aj ℝ q14 q374 q375)
   have q377 := Cash.Proof.normMul _ (Scale.dust P.s + Shape.vol I / q93) _ _ _ (@Cash.Proof.normNat ℝ q14 16) q371 q376
   have q378 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 q4) q377 (@Cash.Proof.right0 ℝ _ q374 q375 _ _ _ (@Cash.Proof.ajs ℝ _ _ q374) (@Cash.Proof.aj ℝ _ _ q375))
   have q379 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q14 (Arm.spark A T)) (@Cash.Proof.normAtom ℝ q14 (dues D I)) (@Cash.Proof.aj ℝ _ _ _)
   have q380 := @Cash.Proof.cLeaf ℝ q14 q132 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q381 := @Cash.Proof.cLeaf ℝ q14 q133 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q382 := Cash.Proof.both _ _ _ _ _ _ _ q380 q381 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
   let q383 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q132) (Cash.Proof.leaf ⟨0, 1, 0⟩ q133)
   have q384 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q374 (Cash.Proof.leaf ⟨1, 0, 0⟩ q88)) (Cash.Proof.node q383 q375)
   have q385 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q14 q375 q383) q384
   have q386 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
   have q387 := Cash.Proof.normSub (q4 + 16 * Scale.fee P.s (Shape.vol I)) _ _ _ _ q378 (Cash.Proof.normNeg _ _ _ q379 q382) q385
   have q388 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q387 (floor h)
   have q389 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q150 rfl
   have q390 := Cash.Proof.preR q5 _ _ _ 64 (@Cash.Proof.epsR ℝ q14 q99)
   have q391 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) q390 rfl
   let q392 := Cash.Proof.pre q5 64 q99
   let q393 := Cash.Proof.leaf ⟨16, 0, 0⟩ q392
   let q394 := Cash.Proof.leaf ⟨1, 0, 0⟩ q154
   have q395 := Cash.Proof.mulL _ _ _ _ _ _ q391 q389 (@Cash.Proof.aj ℝ q14 q393 q394)
   have q396 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) q180 rfl
   have q397 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q165 rfl
   have q398 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q167 rfl
   let q399 := Cash.Proof.leaf ⟨0, 1, 0⟩ q169
   let q400 := Cash.Proof.leaf ⟨0, 1, 0⟩ q171
   have q401 := Cash.Proof.mulL _ _ _ _ _ _ q397 q398 (@Cash.Proof.aj ℝ q14 q399 q400)
   let q402 := Cash.Proof.node q399 q400
   let q403 := Cash.Proof.leaf ⟨16, 0, 0⟩ q182
   have q404 := Cash.Proof.mulL _ _ _ _ _ _ q401 q396 (@Cash.Proof.aj ℝ q14 q402 q403)
   let q405 := Cash.Proof.node q402 q403
   have q406 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q393 q394) q405
   have q407 := Cash.Proof.hmul _ _ _ _ _ q388 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q149 rfl) (Cash.Proof.mulL _ _ _ _ _ _ q395 q404 q406)
   have q408 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q14 q33) rfl
   have q409 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (Cash.Proof.preL q5 _ _ _ 64 q209) rfl
   let q410 := Cash.Proof.leaf ⟨16, 0, 0⟩ q33
   have q411 := @Cash.Proof.aj ℝ q14 q410 (Cash.Proof.leaf ⟨0, 16, 0⟩ q392)
   have q412 := Cash.Proof.heqMul _ _ _ q206 (Cash.Proof.mulL _ _ _ _ _ _ q408 q409 q411)
   have q413 := @Cash.Proof.cLeaf ℝ q14 q392 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
   have q414 := @Cash.Proof.left0 ℝ _ q393 q394 (Cash.Proof.leaf ⟨0, 16, 0⟩ q392) Cash.Proof.z q394 q413 (@Cash.Proof.azl ℝ q14 q394)
   have q415 := Cash.Proof.right1 _ _ _ _ _ q414 (@Cash.Proof.aj ℝ q14 q410 q394)
   have q416 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q410 q394) q405
   have q417 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q407 q412 (Cash.Proof.left0 _ _ _ _ _ q415 q416)
   have q418 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) q60 rfl
   have q419 := Cash.Proof.preR q28 _ _ _ 1 (@Cash.Proof.epsR ℝ q14 q88)
   have q420 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q5 _ _ _ 64 q419) rfl
   let q421 := Cash.Proof.leaf ⟨16, 0, 0⟩ q63
   let q422 := Cash.Proof.leaf ⟨1, 0, 0⟩ q240
   have q423 := Cash.Proof.mulL _ _ _ _ _ _ q418 q420 (@Cash.Proof.aj ℝ q14 q421 q422)
   have q424 := Cash.Proof.preR q28 _ _ _ 1 (@Cash.Proof.epsR ℝ q14 q132)
   have q425 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q5 _ _ _ 64 q424) rfl
   have q426 := Cash.Proof.preR q28 _ _ _ 1 (@Cash.Proof.epsR ℝ q14 q133)
   have q427 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q5 _ _ _ 64 q426) rfl
   let q428 := Cash.Proof.leaf ⟨0, 1, 0⟩ q254
   let q429 := Cash.Proof.leaf ⟨0, 1, 0⟩ q257
   have q430 := Cash.Proof.mulL _ _ _ _ _ _ q425 q427 (@Cash.Proof.ajs ℝ q14 q428 q429)
   have q431 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (Cash.Proof.preL q5 _ _ _ 64 q264) rfl
   let q432 := Cash.Proof.node q429 q428
   have q433 := @Cash.Proof.aj ℝ q14 q432 (Cash.Proof.leaf ⟨16, 0, 0⟩ q266)
   have q434 := Cash.Proof.mulL _ _ _ _ _ _ q423 (Cash.Proof.mulL _ _ _ _ _ _ q430 q431 q433) (@Cash.Proof.ajs ℝ _ _ _)
   have q435 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q417 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q27 rfl) q434
   have q436 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q14 q271) rfl
   have q437 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) q273 rfl
   let q438 := Cash.Proof.leaf ⟨16, 0, 0⟩ q271
   have q439 := @Cash.Proof.aj ℝ q14 q438 (Cash.Proof.leaf ⟨0, 16, 0⟩ q266)
   have q440 := Cash.Proof.heqMul _ _ _ q296 (Cash.Proof.mulL _ _ _ _ _ _ q436 q437 q439)
   have q441 := @Cash.Proof.cLeaf ℝ q14 q266 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
   let q442 := Cash.Proof.node q438 q432
   have q443 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q14 q432 q438) q441 (@Cash.Proof.azr ℝ q14 q442)
   have q444 := @Cash.Proof.aj ℝ q14 q442 (Cash.Proof.node q421 q422)
   have q445 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q435 q440 (Cash.Proof.left0 _ _ _ _ _ q443 q444)
   have q446 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preB ℝ _ q5 q256 q38 _ 64 63 (@Cash.Proof.preB ℝ _ q28 q133 _ q133 1 1 (@Cash.Proof.epsR ℝ q14 q133))) rfl
   have q447 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preB ℝ _ q5 q253 q38 _ 64 63 (@Cash.Proof.preB ℝ _ q28 q132 _ q132 1 1 (@Cash.Proof.epsR ℝ q14 q132))) rfl
   let q448 := Cash.Proof.leaf ⟨0, 1, 0⟩ q348
   let q449 := Cash.Proof.leaf ⟨0, 1, 0⟩ q346
   have q450 := Cash.Proof.mulL _ _ _ _ _ _ q446 q447 (@Cash.Proof.ajs ℝ q14 q448 q449)
   have q451 := Cash.Proof.preB q5 _ _ _ 64 63 (@Cash.Proof.epsL ℝ q14 q38)
   have q452 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) q451 rfl
   have q453 := @Cash.Proof.aj ℝ q14 (Cash.Proof.leaf ⟨16, 0, 0⟩ q353) (Cash.Proof.node q449 q448)
   have q454 := Cash.Proof.preB q28 _ _ _ 1 1 (@Cash.Proof.epsR ℝ q14 q33)
   have q455 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (Cash.Proof.preR q5 _ _ _ 63 q454) rfl
   have q456 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preB ℝ _ q5 q239 q38 _ 64 63 (@Cash.Proof.preB ℝ _ q28 q88 _ q88 1 1 (@Cash.Proof.epsR ℝ q14 q88))) rfl
   let q457 := Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre q5 63 q358)
   have q458 := @Cash.Proof.ajs ℝ q14 q457 (Cash.Proof.leaf ⟨1, 0, 0⟩ q342)
   have q459 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q452 q450 q453) (Cash.Proof.mulL _ _ _ _ _ _ q455 q456 q458) (@Cash.Proof.aj ℝ _ _ _)
   have q460 := Grains.Proof.pre_pos _ 63 _ (Grains.Proof.lower _ _ _ q11 q12) q27
   have q461 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q445 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q460 rfl) q459
   have q462 := @Cash.Proof.aLeaf ℝ q14 q353 (⟨5, 0, 0⟩) (⟨16, 0, 0⟩) (⟨21, 0, 0⟩) rfl
   have q463 := @Cash.Proof.cLeaf ℝ q14 q346 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q464 := @Cash.Proof.cLeaf ℝ q14 q348 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q465 := @Cash.Proof.both ℝ _ q347 q349 q449 q448 Cash.Proof.z Cash.Proof.z Cash.Proof.z q463 q464 (@Cash.Proof.azl ℝ q14 Cash.Proof.z)
   let q466 := Cash.Proof.leaf ⟨21, 0, 0⟩ q353
   have q467 := Cash.Proof.both _ _ _ _ _ _ _ q462 q465 (@Cash.Proof.azr ℝ q14 q466)
   have q468 := Cash.Proof.left0 _ _ _ _ _ q467 (@Cash.Proof.aj ℝ q14 q466 q359)
   let q469 := Cash.Proof.node q364 q365
   let q470 := Cash.Proof.node q466 q359
   have q471 := Cash.Proof.left1 _ _ _ _ _ q468 (@Cash.Proof.aj ℝ q14 q469 q470)
   have q472 := @Cash.Proof.cLeaf ℝ q14 q342 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q473 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q342) q341 (Cash.Proof.leaf ⟨1, 0, 0⟩ q342) Cash.Proof.z q341 q472 (@Cash.Proof.azl ℝ q14 q341)
   have q474 := Cash.Proof.right0 _ _ _ _ _ q473 (@Cash.Proof.aj ℝ q14 q341 q457)
   have q475 := @Cash.Proof.aj ℝ q14 (Cash.Proof.node q469 q470) (Cash.Proof.node q341 q457)
   have q477 := Cash.Proof.preB q5 _ _ _ 63 64 (@Cash.Proof.epsR ℝ q14 q38)
   have q478 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨21, 0, 0⟩) (⟨21, 0, 0⟩) q477 rfl
   have q479 := Cash.Proof.preB q28 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q14 q33)
   have q480 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB q5 _ _ _ 63 1 q479) rfl
   have q481 := Cash.Proof.mulR _ _ _ _ _ _ q478 q480 (@Cash.Proof.aj ℝ q14 q466 q359)
   have q482 := Cash.Proof.preB q28 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q14 q16)
   have q483 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB q5 _ _ _ 63 1 q482) (@Eq.refl Bool true)
   have q484 := Cash.Proof.preL q28 _ _ _ 1 (@Cash.Proof.epsL ℝ q14 q75)
   have q485 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q5 _ _ _ 63 64 q484) rfl
   have q486 := Cash.Proof.mulR _ _ _ _ _ _ q485 q483 (@Cash.Proof.ajs ℝ q14 q365 q364)
   have q487 := Cash.Proof.mulR _ _ _ _ _ _ q481 q486 (@Cash.Proof.ajs ℝ q14 q470 q469)
   have q488 := Cash.Proof.mulR _ _ _ _ _ _ q487 (@Cash.Proof.mulR ℝ _ q421 q289 _ q457 q341 _ (@Cash.Proof.mLeaf ℝ _ _ q63 _ _ _ _ (@Cash.Proof.preL ℝ _ q5 q38 q63 q358 63 q479) (@Eq.refl Bool true)) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
     (@Cash.Proof.preB ℝ _ q5 q38 _ q38 63 65 (@Cash.Proof.epsR ℝ q14 q38)) (@Eq.refl Bool true)) (@Cash.Proof.ajs ℝ _ q457 q341)) q475
   have q490 := @Cash.Proof.cLeaf ℝ q14 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q491 := Cash.Proof.leaf ⟨21, 0, 0⟩ q271
   have q492 := Cash.Proof.right1 _ _ _ _ _ q490 (@Cash.Proof.azr ℝ q14 q491)
   have q493 := Cash.Proof.right0 _ _ _ _ _ q492 (@Cash.Proof.aj ℝ q14 q491 q304)
   have q494 := @Cash.Proof.cLeaf ℝ q14 q63 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
   have q495 := @Cash.Proof.right0 ℝ _ q421 q289 (Cash.Proof.leaf ⟨0, 16, 0⟩ q63) Cash.Proof.z q289 q494 (@Cash.Proof.azl ℝ q14 q289)
   let q496 := Cash.Proof.node q491 q304
   have q497 := Cash.Proof.both _ _ _ _ _ _ _ q493 q495 (@Cash.Proof.aj ℝ q14 q496 q289)
   have q499 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨21, 0, 0⟩) (⟨21, 0, 0⟩) q319 rfl
   have q500 := Cash.Proof.mulR _ _ _ _ _ _ q499 q334 (@Cash.Proof.aj ℝ q14 q491 q304)
   have q501 := Cash.Proof.mulR _ _ _ _ _ _ q313 q500 (@Cash.Proof.ajs ℝ q14 q289 q496)
   have q503 := @Cash.Proof.cLeaf ℝ q14 q248 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q504 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 63 q75)
   have q505 := Cash.Proof.right0 _ _ _ _ _ q503 (@Cash.Proof.azl ℝ q14 q504)
   let q506 := Cash.Proof.leaf ⟨21, 0, 0⟩ (Cash.Proof.pre q5 63 Cash.Proof.eps)
   have q507 := Cash.Proof.right1 _ _ _ _ _ q505 (@Cash.Proof.aj ℝ q14 q506 q504)
   let q508 := Cash.Proof.leaf ⟨0, 1, 0⟩ q271
   let q509 := Cash.Proof.node q506 q504
   have q510 := Cash.Proof.right1 _ _ _ _ _ q507 (@Cash.Proof.aj ℝ q14 q508 q509)
   have q512 := Cash.Proof.preB q5 _ _ _ 63 1 (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps)
   have q513 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q512 rfl
   have q514 := @Cash.Proof.epsR ℝ q14 (Cash.Proof.pre q5 63 Cash.Proof.eps)
   have q515 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨21, 0, 0⟩) (⟨21, 0, 0⟩) q514 rfl
   have q516 := Cash.Proof.preL q5 _ _ _ 63 (@Cash.Proof.epsL ℝ q14 q75)
   have q517 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q516 rfl
   have q518 := Cash.Proof.mulR _ _ _ _ _ _ q515 q517 (@Cash.Proof.aj ℝ q14 q506 q504)
   have q519 := Cash.Proof.mulR _ _ _ _ _ _ q518 q513 (@Cash.Proof.ajs ℝ q14 q509 q508)
   have q521 := Iff.mp (@abs_le _ _ _ Real.instIsOrderedAddMonoid d 1) j
   have q522 := @Cash.Proof.cLeaf ℝ q14 q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q523 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q14 d) q522
   have q524 := @Cash.Proof.aj ℝ q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q75)
   have q525 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q14) q523 q524
   have q526 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q525 (And.right q521)
   have q527 := @Cash.Proof.aLeaf ℝ q14 Cash.Proof.eps (⟨21, 0, 0⟩) (⟨1, 0, 0⟩) (⟨22, 0, 0⟩) rfl
   have q528 := @Cash.Proof.azr ℝ q14 (Cash.Proof.leaf ⟨22, 0, 0⟩ Cash.Proof.eps)
   have q529 := @Cash.Proof.aj ℝ q14 (Cash.Proof.leaf ⟨22, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q327)
   have q530 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q527 q522 q528) q529
   have q531 := Grains.Proof.step _ _ _ q11 q12 0 1 _ 1 _ _ (Grains.Proof.nil q5) rfl
   have q532 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 32 Cash.Proof.eps q327 q531 rfl
   have q533 := Grains.Proof.step _ _ _ q9 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1024 Cash.Proof.eps q327 q532 rfl
   have q534 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q8 0 0 _ 1024 Cash.Proof.eps q327 q533 rfl
   have q535 := Grains.Proof.repay 1000000 1024 13 Cash.Proof.eps q327 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ Cash.Proof.eps) q328)
     (Grains.Proof.b_one 1000000 rfl) q534 rfl (@Cash.Proof.aj ℝ _ _ q328)
   have q536 := @Cash.Proof.hpos ℝ q14 (⟨11, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q537 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨11, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 22, 0⟩)
     (@Cash.Proof.epsL ℝ q14 Cash.Proof.eps) rfl
   have q538 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨11, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨11, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@Cash.Proof.epsR ℝ q14 q327) rfl
   have q539 := @Cash.Proof.aj ℝ q14 (Cash.Proof.leaf ⟨0, 22, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨11, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q327)
   have q540 := Cash.Proof.hmul _ _ _ _ _ q535 q536 (Cash.Proof.mulL _ _ _ _ _ _ q537 q538 q539)
   have q541 := Grains.Proof.pos (⟨499999999999999999999999999999999999999999999999999999999999999999999999999989, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q32 rfl
   have q542 := @Cash.Proof.aj ℝ q14 (Cash.Proof.leaf ⟨0, 22, 0⟩ Cash.Proof.eps) q328
   have q543 := @Cash.Proof.aLeaf ℝ q14 q327 (⟨11, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨499999999999999999999999999999999999999999999999999999999999999999999999999989, 0, 499999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q544 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q540 q541 (Cash.Proof.left1 _ _ _ _ _ q543 q542)
   have q546 := fun (q1 : ¬q3 - 1 * q4 ≤ d * wr a + q7) => have q148 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q147 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q187 := (Cash.Proof.hmul _ _ _ _ _ q148 (Grains.Proof.pos
     (⟨1, 0, 0⟩) _ q149 rfl) q186 :); have q236 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q187 q223 (Cash.Proof.left1 _ _ _ _ _ q234 q235) :); have q270 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q236 (Grains.Proof.pos
     (⟨1, 0, 0⟩) _ q27 rfl) q269 :); have q311 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q270 q297 (Cash.Proof.both _ _ _ _ _ _ _ q306 q309 q310) :); have q337 := (Grains.Proof.reduce Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos
     (⟨1, 0, 0⟩) _ q32 rfl) q311 q336 :); have q370 := (Cash.Proof.hmul _ _ _ _ _ q337 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q369 rfl) q368 :); have q476 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q370 q461
     (Cash.Proof.both _ _ _ _ _ _ _ q471 q474 q475) :); have q489 := (Grains.Proof.reduce Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q460 rfl) q476 q488 :);
     have q498 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q66 q489 q497 :); have q502 := (Grains.Proof.reduce Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q32 rfl) q498 q501 :);
     have q511 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q31 q502 q510 :); have q520 := (Grains.Proof.reduce Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q13 rfl) q511 q519 :);
     have q545 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hadd _ _ _ _ _ q520 q526 q530) q544 (@Cash.Proof.both ℝ _ _ _ _ q328 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
     (@Cash.Proof.cLeaf ℝ _ q327 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q14 Cash.Proof.z)) :); (Cash.Proof.hfalse q545 :)
   exact Classical.byContradiction q546)

lemma sound : A.cut.Sound T where
  toFeasible := h.feasible
  stable := h.stable
  linear _ l := (Finset.mem_singleton.mp l).symm ▸ h.linear
  absorb _ _ _ l r n := (n ((Finset.mem_singleton.mp l).trans (Finset.mem_singleton.mp r).symm)).elim
  swaps l r n := (n ((Finset.mem_singleton.mp l).trans (Finset.mem_singleton.mp r).symm)).elim

end Loaded
end Arm
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
