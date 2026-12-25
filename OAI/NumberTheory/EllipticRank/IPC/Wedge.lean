-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.IPC.Temper
public import OAI.NumberTheory.EllipticRank.IPC.Plank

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

namespace Press
variable {K I : Shape P.g} {a : Bundle P.W (K.prod I)} {img : Bool} {n : ℕ}

variable {T : D.Stage}

lemma live_src {A : D.Press a img n} (h : A.Fit T) (i : Fin n) :
    T.τ.Live T.foot (A.src i) :=
  (A.x.nth i).live_beam a (h.ith i)

lemma live_out (A : D.Press a img n) (T : D.Stage) (i : Fin n) :
    (A.post T).τ.Live (A.post T).foot (A.out i) :=
  .le ((A.post T).in_foot (A.cut.mint T (A.mem i)))

open Stage
namespace Fit

lemma burn_peel {A : D.Press a img n} (h : A.Fit T)
    {f : E.Seat D.machine.fuel} (m : f.root ∉ T.τ.roots)
    {F : Type} {z : E.Ω → F}
    (l : ((A.post T).Fueled f).Live ((A.post T).burner f) z)
    {p : ℝ} (b : (T.Fueled f).Bid none (A.cut.tape T + tap f.sym + tap z 1) p) :
    ((A.post T).Fueled f).H ((A.post T).burner f) z ≤ p - A.full := by
  have m' : f.root ∉ (A.post T).τ.roots := by rwa [A.step,roots_step]
  have d := Finset.disjoint_singleton_right.mpr m
  have e : _ = (A.post T).Fueled f := (h.ready.step_enlarge (f.good 0) d).trans
    (by rw [Fueled,A.step])
  have g := (h.safe.burn m').tap l 1
  rw [H,burner_stamp]
  rw [← e] at g ⊢

  refine ((b.down ?_).peel_cold (s := 1) g).trans ?_
  · rw [Test.dil_one,burner,h.feasible.foot,Cut.tape]
    exact le_of_eq (by ac_rfl)
  · rw [Fueled,h.ready.charge_enlarge (f.good 0) d,h.charge,one_mul]

variable {A : D.Press a false n} (h : A.Fit T)
include h

lemma foot_le_rest (i) : T.foot ≤ A.rest i T := by
  unfold rest Draw.panel
  rw [← T.restore ((A.x.boxes_sub (Finset.univ.erase i)).trans h.sub),A.x.tray_boxes]
  refine add_le_add le_rfl (Finset.sum_le_sum (fun j _ => ?_))
  change _ ≤ A.film j
  rw [film_eq]; exact Test.fst_le

lemma coverage (i) : A.cut.tape T ≤ A.rest i T + tap (right (A.src i)) 1 := by
  rw [tape]
  refine Test.both (((T.base_le _).trans (h.foot_le_rest i)).trans Test.fst_le)
    (Test.sum_le.mpr fun j _ => ?_)
  by_cases n : j = i
  · subst j
    exact Test.both Test.snd_le
      (tap_left ((((A.x.nth i).at_zero a (h.ith i)).trans (h.foot_le_rest i)).trans Test.fst_le))
  exact ((other_tile n).trans Test.snd_le).trans Test.fst_le

lemma read_gap {i j} (ne : i ≠ j) {f : E.Seat D.machine.fuel} (m : f.root ∉ T.τ.roots) :
    (T.Fueled f).Bid none
      (A.rest i T + tap f.sym + tap (A.src i - D.machine.T f _ (A.src j)) 1)
      (T.τ.p (A.rest i T) + (wr a + we a)) := by
  have b := (f.add_good (h.rest_good i) m 0).bid
  rw [f.add_p (h.rest_good i) m,zero_mul,add_zero] at b
  refine (b.addH ?_ (h.g.toSafe.burn m)
    (burn_live h.R (h.type_src j) (live_src h i) (live_src h j)) ?_).mono
    (add_le_add le_rfl (h.g.bundle a h.nh h.R _ _ (h.ith i) (h.ith j) (A.x.nth_dis ne) m))
  · apply Knows.blind
    simpa [burner,rest] using add_le_add
      (A.x.panel_stamp (blueprint a false) h.sub (Finset.univ.erase i))
      (le_refl (tap f.sym))
  · rw [burner_stamp]
    simpa [burner] using add_le_add (h.foot_le_rest i) (le_refl (tap f.sym))

lemma recover {i j} (ne : i ≠ j) {f : E.Seat D.machine.fuel} (m : f.root ∉ T.τ.roots) :
    (T.Fueled f).Bid none
      (A.cut.tape T + tap f.sym + tap (A.out i - D.machine.T f _ (A.out j)) 1)
      (T.τ.p (A.rest i T) + (wr a + we a) + P.s.dust) := by
  have v : I.vol ≤ P.s.H := by
    have z := h.size; rw [Shape.vol_prod] at z; (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                 have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                 let q4 := Cash.Proof.pre (Shape.vol K) 1 Cash.Proof.eps
                                                 have q5 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                 have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Shape.vol K)) q3 q5
                                                 have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (@Shape.vol_nonneg P.g K)
                                                 let q8 := Cash.Proof.pre (Scale.H P.s) 1 Cash.Proof.eps
                                                 have q9 := @Cash.Proof.cLeaf ℝ q2 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Scale.H P.s)) q9
                                                 have q11 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Shape.vol I) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                                                 have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Shape.vol I)) q10 q11
                                                 have q14 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Shape.vol I) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q15 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q16 := Cash.Proof.both _ _ _ _ _ _ _ q14 q15 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                 have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Shape.vol K)) (@Cash.Proof.normAtom ℝ q2 (Shape.vol I)) (@Cash.Proof.ajs ℝ _ _ _)) q16
                                                 let q18 : ℝ := Cash.Proof.pre (Nat.cast P.s.M) 1 Cash.Proof.eps
                                                 let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
                                                 have q20 := @Cash.Proof.ajs ℝ q2 q19 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                                 have q21 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Shape.vol I) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q4) q19)
                                                 have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast P.s.M)) q17 (Cash.Proof.right1 _ _ _ _ _ q20 q21)
                                                 have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 z
                                                 have q26 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                                 have q27 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q26
                                                 have q28 := Grains.Proof.lower _ _ _ q27 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                                 have q29 := Grains.Proof.lower _ _ _ q28 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                 have q30 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                 have q31 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                                 have q32 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q29 q30) (Grains.Proof.head _ _ _ _ q31)
                                                 have q33 := Grains.Proof.lower _ _ _ q32 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q31))
                                                 have q34 := Grains.Proof.lower _ _ _ q33 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q31)))
                                                 have q35 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q31)))
                                                 have q36 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q31)))
                                                 have q37 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q34 q35) (Grains.Proof.head _ _ _ _ q36) 0 1 _ 1 _ _ (Grains.Proof.nil (Scale.H P.s)) rfl
                                                 have q38 := Grains.Proof.step _ _ _ q34 q35 0 0 _ 1000000 Cash.Proof.eps q8 q37 rfl
                                                 have q39 := Grains.Proof.step _ _ _ q33 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q31))) 0 0 _ 1000000000000 Cash.Proof.eps q8 q38 rfl
                                                 have q40 := Grains.Proof.step _ _ _ q32 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q31)) 0 0 _ 1000000000000000000 Cash.Proof.eps q8 q39 rfl
                                                 have q41 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q29 q30) (Grains.Proof.head _ _ _ _ q31) 1 0 _ 999999999999999999999999 Cash.Proof.eps q8 q40 rfl
                                                 have q42 := Grains.Proof.step _ _ _ q29 q30 0 0 _ 63999999999999999999999936 q18 q8 q41 rfl
                                                 have q43 := Grains.Proof.step _ _ _ q28 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                   (Scale.grain P.s))))) 0 0 _ 2047999999999999999999997952 q18 q8 q42 rfl
                                                 have q44 := Grains.Proof.step _ _ _ q27 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                                   (Scale.grain P.s)))) 0 0 _ 65535999999999999999999934464 q18 q8 q43 rfl
                                                 have q45 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _
                                                   (@Scale.grain _))) 0 0 _ 65535999999999999999999934464 q18 q8 q44 rfl
                                                 have q46 := Grains.Proof.repay 1000000 65535999999999999999999934464 13 q18 q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf
                                                   ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q18)) (Grains.Proof.b_one 1000000 rfl) q45 rfl (@Cash.Proof.ajs ℝ _ _ _)
                                                 have q47 := @Cash.Proof.hpos ℝ q2 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                                 have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                   (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@Cash.Proof.epsR ℝ q2 q8) rfl
                                                 have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                                   (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q18) rfl
                                                 let q50 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
                                                 have q51 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q8) q50
                                                 have q52 := Cash.Proof.hmul _ _ _ _ _ q46 q47 (Cash.Proof.mulL _ _ _ _ _ _ q48 q49 q51)
                                                 have q53 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q34 q35) (Grains.Proof.head _ _ _ _ q36)
                                                 have q54 := Grains.Proof.pre_pos _ 1 _ q53 Grains.Proof.eps_pos
                                                 have q55 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q54 rfl
                                                 have q56 := @Cash.Proof.aLeaf ℝ q2 q8 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                                   (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                                 have q57 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) q50
                                                 have q58 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q52 q55 (Cash.Proof.left0 _ _ _ _ _ q56 q57)
                                                 have q60 := fun (q1 : ¬Shape.vol I ≤ Scale.H P.s) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :);
                                                   have q24 := (Cash.Proof.hadd _ _ _ _ _ q13 q23 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q14 (@Cash.Proof.right0 ℝ _ _ q19 _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q19))
                                                   (@Cash.Proof.azl ℝ _ _)) :); have q25 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q24 (@Cash.Proof.right0 ℝ _ _ q19 _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q15
                                                   (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ q19)) :); have q59 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q25 q58 (@Cash.Proof.both ℝ _ _ q19 _ q50 _ _ _
                                                   (@Cash.Proof.cLeaf ℝ _ q8 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q18 _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q59 :)
                                                 exact Classical.byContradiction q60)
  have F := (h.R.T_right f (h.type_src j)).symm.tap
    (h.R.forward I v f _ (typed_right h.R (h.type_src j)) 1 0 (T.Fueled f))
  simp at F
  have Y : tap (right (A.src j)) 1 ≤ A.rest i T :=
    Test.fst_le.trans ((other_tile (A := A) ne.symm).trans Test.snd_le)
  have b := (h.read_gap ne m).use F ((add_le_add Y le_rfl).trans Test.fst_le)
  have b := b.free (((Mist.refl (left (A.src i))).sub
    (h.R.T_left f (h.type_src j))).may _ 1) (tap_left (a := A.src i - D.machine.T f _ (A.src j)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                      have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (src A i - D.machine.T f (Shape.prod K I) (src A j)) 1)
                                                                                                      exact Test.subleft (tap (right (D.machine.T f (Shape.prod K I) (src A j))) 1) (Test.subright (rest A i T + tap (Seat.sym f)) q1))))
  refine b.down (Test.both (Test.both ((h.coverage i).trans ?_) (by (set_option backward.isDefEq.respectTransparency false in
                                                                     have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym f))
                                                                     have q2 := Test.subleft (tap (src A i - D.machine.T f (Shape.prod K I) (src A j)) 1) (Test.subright (rest A i T) q1)
                                                                     have q3 := Test.subleft (tap (right (D.machine.T f (Shape.prod K I) (src A j))) 1) q2
                                                                     exact Test.subleft (tap (left (src A i) - D.machine.T f K (left (src A j))) 1) q3))) Test.snd_le)
  exact Test.both (by (set_option backward.isDefEq.respectTransparency false in
                       have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (rest A i T)
                       have q2 := Test.subleft (tap (src A i - D.machine.T f (Shape.prod K I) (src A j)) 1) (Test.subleft (tap (Seat.sym f)) q1)
                       have q3 := Test.subleft (tap (right (D.machine.T f (Shape.prod K I) (src A j))) 1) q2
                       exact Test.subleft (tap (left (src A i) - D.machine.T f K (left (src A j))) 1) q3))
    (Test.tap_of_sub _ (tap_right (a := A.src i - D.machine.T f _ (A.src j)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                  have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (src A i - D.machine.T f (Shape.prod K I) (src A j)) 1)
                                                                                  have q2 := Test.subleft (tap (right (D.machine.T f (Shape.prod K I) (src A j))) 1) (Test.subright (rest A i T + tap (Seat.sym f)) q1)
                                                                                  exact Test.subleft (tap (left (src A i) - D.machine.T f K (left (src A j))) 1) q2))) (Test.snd_le.trans Test.fst_le))

lemma kernel_abs {i j} (ne : i ≠ j) : (A.post T).Absorbs (A.tag i) (A.tag j) := by
  intro f m'
  have m : f.root ∉ T.τ.roots := by rwa [A.step,roots_step] at m'
  refine (h.burn_peel m (burn_live h.R (h.type_out j) (A.live_out T i) (A.live_out T j))
    (h.recover ne m)).trans ?_
  change _ ≤ wr a - A.b + A.stamp.err
  have p := h.rest_price i; rw [kernel_score] at p
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Trace.p T.τ (rest A i T)
   let q3 := q2 + (wr a + we a) + Scale.dust P.s - full A
   let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   let q6 := Cash.Proof.pre (we a) 1 Cash.Proof.eps
   let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
   have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (we a)) q5 (@Cash.Proof.azr ℝ q4 q7)
   have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (@we_nn P (Shape.prod K I) a)
   have q10 := Grains.Proof.pos (⟨4, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
   have q12 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q13 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q12
   have q14 := Grains.Proof.lower _ _ _ q13 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q15 := Grains.Proof.lower _ _ _ q14 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q16 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q17 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q18 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q15 q16) (Grains.Proof.head _ _ _ _ q17)
   have q19 := Grains.Proof.lower _ _ _ q18 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q17))
   have q20 := Grains.Proof.lower _ _ _ q19 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q17)))
   have q21 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q17)))
   have q22 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q17)))
   have q23 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q20 q21) (Grains.Proof.head _ _ _ _ q22)
   have q24 := Grains.Proof.pre_pos _ 1 _ q23 Grains.Proof.eps_pos
   let q25 := Cash.Proof.pre (b A) 1 Cash.Proof.eps
   have q26 := @Cash.Proof.cLeaf ℝ q4 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (b A)) q26
   let q28 := Cash.Proof.pre (full A) 1 Cash.Proof.eps
   let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
   let q30 := Cash.Proof.leaf ⟨0, 1, 0⟩ q25
   have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (full A)) q27 (@Cash.Proof.aj ℝ q4 q29 q30)
   let q32 := Cash.Proof.pre (loss A) 1 Cash.Proof.eps
   let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ q32
   have q34 := @Cash.Proof.aj ℝ q4 q29 (Cash.Proof.node q30 q33)
   have q35 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q30 q33) q34
   have q36 := Cash.Proof.normAdd _ _ _ _ _ q31 (@Cash.Proof.normAtom ℝ q4 (loss A)) q35
   let q37 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q38 := @Cash.Proof.cLeaf ℝ q4 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q38
   let q40 := Cash.Proof.leaf ⟨0, 1, 0⟩ q37
   let q41 := Cash.Proof.node q33 q40
   have q42 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q33 q40) (@Cash.Proof.aj ℝ q4 q30 q41)
   have q43 := @Cash.Proof.aj ℝ q4 q29 (Cash.Proof.node q30 q41)
   have q44 := Cash.Proof.normSub _ _ _ _ _ q36 q39 (Cash.Proof.left1 _ _ _ _ _ q42 q43)
   have q45 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q44 p
   let q46 := Scale.H P.s
   have q47 := Cash.Proof.preR q46 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q32)
   have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
   have q49 := @Cash.Proof.preR ℝ _ q46 q37 Cash.Proof.eps q37 1 (@Cash.Proof.epsR ℝ q4 q37)
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q49 (@Eq.refl Bool true)
   let q51 := Cash.Proof.pre q46 1 q32
   let q52 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
   let q53 := Cash.Proof.pre q46 1 q37
   let q54 := Cash.Proof.leaf ⟨0, 1, 0⟩ q53
   have q55 := Cash.Proof.mulL _ _ _ _ _ _ q48 q50 (@Cash.Proof.aj ℝ q4 q52 q54)
   have q56 := Cash.Proof.preR q46 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q25)
   have q57 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q56 rfl
   let q58 := Cash.Proof.pre q46 1 q25
   let q59 := Cash.Proof.leaf ⟨0, 1, 0⟩ q58
   let q60 := Cash.Proof.node q52 q54
   have q61 := Cash.Proof.mulL _ _ _ _ _ _ q57 q55 (@Cash.Proof.ajs ℝ q4 q59 q60)
   have q62 := Cash.Proof.preR q46 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q28)
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q62 rfl
   let q64 := Cash.Proof.pre q46 1 q28
   let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ q64
   have q66 := @Cash.Proof.ajs ℝ q4 q65 (Cash.Proof.node q60 q59)
   have q67 := Cash.Proof.hmul _ _ _ _ _ q45 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q24 rfl) (Cash.Proof.mulL _ _ _ _ _ _ q63 q61 q66)
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q6) rfl
   have q69 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 5) (@Cash.Proof.normAtom ℝ q4 (we a)) q68
   have q70 := @Cash.Proof.ajs ℝ q4 q33 (Cash.Proof.leaf ⟨5, 0, 0⟩ q6)
   have q71 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (loss A)) q69 q70
   have q72 := Cash.Proof.normAdd _ _ _ _ _ q71 (@Cash.Proof.normAtom ℝ q4 (q46⁻¹)) (@Cash.Proof.left0 ℝ _ _ q33 _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q33))
   have q73 := @Cash.Proof.cLeaf ℝ q4 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q74 := Cash.Proof.pre q46⁻¹ 1 Cash.Proof.eps
   have q75 := @Cash.Proof.cLeaf ℝ q4 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q76 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
   have q77 := Cash.Proof.both _ _ _ _ _ _ _ q75 q76 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q78 := Cash.Proof.both _ _ _ _ _ _ _ q77 q73 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q79 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 ((stamp A).err)) (Cash.Proof.normNeg _ _ _ q72 q78) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q80 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q79 (@fines E P D K I a false n A)
   have q81 := Cash.Proof.preR q46 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q6)
   have q82 := Cash.Proof.mLeaf _ _ _ (⟨0, 5, 0⟩) (⟨1, 0, 0⟩) (⟨0, 5, 0⟩) q81 rfl
   let q83 := Cash.Proof.pre (stamp A).err 1 Cash.Proof.eps
   have q84 := Cash.Proof.preR q46 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q83)
   have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q84 rfl
   let q86 := Cash.Proof.pre q46 1 q6
   let q87 := Cash.Proof.leaf ⟨0, 5, 0⟩ q86
   let q88 := Cash.Proof.pre q46 1 q83
   let q89 := Cash.Proof.leaf ⟨1, 0, 0⟩ q88
   have q90 := Cash.Proof.mulL _ _ _ _ _ _ q82 q85 (@Cash.Proof.aj ℝ q4 q87 q89)
   have q91 := Cash.Proof.preR q46 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q74)
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q91 rfl
   let q93 := Cash.Proof.pre q46 1 q74
   let q94 := Cash.Proof.leaf ⟨0, 1, 0⟩ q93
   let q95 := Cash.Proof.node q87 q89
   have q96 := Cash.Proof.mulL _ _ _ _ _ _ q92 q90 (@Cash.Proof.aj ℝ q4 q94 q95)
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q47 rfl
   have q98 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node q94 q95) (Cash.Proof.leaf ⟨0, 1, 0⟩ q51)
   have q99 := Cash.Proof.hmul _ _ _ _ _ q80 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q24 rfl) (Cash.Proof.mulL _ _ _ _ _ _ q96 q97 q98)
   have q100 := Cash.Proof.preL q46 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q74)
   have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q100 rfl
   let q102 := Cash.Proof.leaf ⟨1, 0, 0⟩ q93
   have q103 := @Cash.Proof.ajs ℝ q4 q102 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q104 := Grains.Proof.invert _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q46) (@Cash.Proof.normAtom ℝ q4 (q46⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q24 rfl) q101 q103
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q93) (@Eq.refl Bool true)
   have q107 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q102
   have q108 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q102 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q102 (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 1, 0⟩ Cash.Proof.eps) q102) q105 q106 q107
   have q109 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q99 (Cash.Proof.heqMul _ _ _ q104 q108) (@Cash.Proof.both ℝ _ _ _ _ q102 _ q95 _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.left0 ℝ _ q94 q95 q102 _ q95 (@Cash.Proof.cLeaf ℝ _ q93 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q95)) (@Cash.Proof.aj ℝ _ _ q95))
   have q110 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q54
   have q111 := @Cash.Proof.cLeaf ℝ q4 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q112 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q113 := @Cash.Proof.right1 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q51) q52 Cash.Proof.z (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q111 q112
   let q114 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q54
   have q115 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q113 q110) (@Cash.Proof.aj ℝ q4 q114 q59)
   have q116 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q114 q59) (Cash.Proof.node q65 q95)
   have q117 := Cash.Proof.both _ _ _ _ _ _ _ q115 (@Cash.Proof.aj ℝ q4 q65 q95) q116
   have q118 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q67 q109 q117
   let q119 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (wr a) 1 Cash.Proof.eps)
   have q120 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (wr a)) (@Cash.Proof.normAtom ℝ q4 (we a)) (@Cash.Proof.aj ℝ q4 q119 q7)
   let q121 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
   let q122 := Cash.Proof.node q119 q7
   have q123 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q120 (@Cash.Proof.ajs ℝ q4 q121 q122)
   let q124 := Cash.Proof.leaf ⟨1, 0, 0⟩ q74
   have q125 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q124 q122) q121
   have q126 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q122 q124) q125
   have q127 := Cash.Proof.normAdd _ _ _ _ _ q123 (@Cash.Proof.normAtom ℝ q4 (q46⁻¹)) q126
   have q128 := @Cash.Proof.cLeaf ℝ q4 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q129 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (full A)) q128
   let q130 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
   let q131 := Cash.Proof.node q130 q7
   have q132 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q7 q130) (@Cash.Proof.aj ℝ q4 q119 q131)
   let q133 := Cash.Proof.node q119 q131
   have q134 := Cash.Proof.left1 _ _ _ _ _ q132 (@Cash.Proof.aj ℝ q4 q124 q133)
   have q135 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q124 q133) q121
   have q136 := Cash.Proof.normSub _ _ _ _ _ q127 q129 (Cash.Proof.left0 _ _ _ _ _ q134 q135)
   have q137 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q119 q30 _ (@Cash.Proof.normAtom ℝ q4 (wr a)) q27 (@Cash.Proof.aj ℝ _ q119 q30)) (@Cash.Proof.normAtom ℝ q4 ((stamp A).err)) (@Cash.Proof.left0 ℝ _ q119 q30 _ _ _
     (@Cash.Proof.aj ℝ _ q119 _) (@Cash.Proof.aj ℝ _ _ q30))
   have q138 := @Cash.Proof.cLeaf ℝ q4 q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q139 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (wr a) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q140 := @Cash.Proof.cLeaf ℝ q4 q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q141 := Cash.Proof.both _ _ _ _ _ _ _ q139 q140 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q142 := Cash.Proof.both _ _ _ _ _ _ _ q141 q138 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   let q143 := Cash.Proof.leaf ⟨0, 1, 0⟩ q83
   let q144 := Cash.Proof.node q7 q143
   have q145 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q7 q143) (@Cash.Proof.aj ℝ q4 q130 q144)
   let q146 := Cash.Proof.node q130 q144
   have q147 := Cash.Proof.both _ _ _ _ _ _ _ q139 q145 (@Cash.Proof.azl ℝ q4 q146)
   have q148 := Cash.Proof.left1 _ _ _ _ _ q147 (@Cash.Proof.aj ℝ q4 q124 q146)
   have q149 := @Cash.Proof.ajs ℝ q4 q121 (Cash.Proof.leaf ⟨1, 0, 0⟩ q25)
   have q150 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q124 q146) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q25) q121)
   have q151 := Cash.Proof.normSub q3 _ _ _ _ q136 (Cash.Proof.normNeg _ _ _ q137 q142) (Cash.Proof.both _ _ _ _ _ _ _ q148 q149 q150)
   have q153 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 rfl
   have q154 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q62 rfl
   have q155 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 rfl
   have q156 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q84 rfl
   let q157 := Cash.Proof.leaf ⟨1, 0, 0⟩ q86
   let q158 := Cash.Proof.leaf ⟨0, 1, 0⟩ q88
   have q159 := Cash.Proof.mulL _ _ _ _ _ _ q155 q156 (@Cash.Proof.aj ℝ q4 q157 q158)
   let q160 := Cash.Proof.leaf ⟨0, 1, 0⟩ q64
   let q161 := Cash.Proof.node q157 q158
   have q162 := Cash.Proof.mulL _ _ _ _ _ _ q154 q159 (@Cash.Proof.aj ℝ q4 q160 q161)
   let q163 := Cash.Proof.node q160 q161
   have q164 := Cash.Proof.mulL _ _ _ _ _ _ q153 q162 (@Cash.Proof.aj ℝ q4 q102 q163)
   have q165 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
   have q166 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
   let q167 := Cash.Proof.leaf ⟨1, 0, 0⟩ q58
   let q168 := Cash.Proof.leaf ⟨1, 0, 0⟩ q53
   have q169 := Cash.Proof.mulL _ _ _ _ _ _ q165 q166 (@Cash.Proof.ajs ℝ q4 q167 q168)
   have q170 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node q102 q163) (Cash.Proof.node q168 q167)
   have q172 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q173 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q93) rfl
   have q174 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q94
   have q175 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q102 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q94 (Cash.Proof.node (Cash.Proof.leaf
     ⟨1, 0, 0⟩ Cash.Proof.eps) q94) q172 q173 q174
   have q176 := @Cash.Proof.cLeaf ℝ q4 q93 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q177 := @Cash.Proof.left0 ℝ _ q102 q163 q94 Cash.Proof.z q163 q176 (@Cash.Proof.azl ℝ q4 q163)
   have q178 := @Cash.Proof.ajs ℝ q4 q168 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   let q179 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q168
   have q180 := Cash.Proof.left0 _ _ _ _ _ q178 (@Cash.Proof.aj ℝ q4 q179 q167)
   have q181 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q179 q167) q163
   have q183 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q184 := @Cash.Proof.cLeaf ℝ q4 q53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q185 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q54 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q168 Cash.Proof.z Cash.Proof.z Cash.Proof.z q183 q184 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q186 := @Cash.Proof.cLeaf ℝ q4 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q187 := @Cash.Proof.both ℝ _ q114 q59 q179 q167 Cash.Proof.z Cash.Proof.z Cash.Proof.z q185 q186 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q188 := @Cash.Proof.cLeaf ℝ q4 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q189 := @Cash.Proof.aLeaf ℝ q4 q86 (⟨0, 5, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q190 := @Cash.Proof.cLeaf ℝ q4 q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q191 := Cash.Proof.leaf ⟨0, 4, 0⟩ q86
   have q192 := Cash.Proof.both _ _ _ _ _ _ _ q189 q190 (@Cash.Proof.azr ℝ q4 q191)
   have q193 := Cash.Proof.both _ _ _ _ _ _ _ q188 q192 (@Cash.Proof.azl ℝ q4 q191)
   have q194 := Cash.Proof.both _ _ _ _ _ _ _ q187 q193 (@Cash.Proof.azl ℝ q4 q191)
   have q196 := Cash.Proof.preL q46 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q6)
   have q197 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) q196 rfl
   have q199 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q201 := fun (q1 : ¬q3 ≤ wr a - b A + (stamp A).err) => have q152 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q151 (@Cash.Proof.negLE ℝ _ q3 _ q1) :); have q171 := (Cash.Proof.hmul _ _ _ _ _ q152 (Grains.Proof.pos
     (⟨1, 0, 0⟩) _ q24 rfl) (Cash.Proof.mulL _ _ _ _ _ _ q164 q169 q170) :); have q182 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q171 (Cash.Proof.heqMul _ _ _ q104 q175) (Cash.Proof.both _ _ _ _ _ _ _ q180 q177 q181) :);
     have q195 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q118 q182 q194 :); have q198 := (Grains.Proof.reduce Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q46 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨0, 4, 0⟩ q6) q191 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q24 rfl) q195 q197 :); have q200 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q9 q10 q11) q198 q199 :); (Cash.Proof.hfalse q200 :)
   exact Classical.byContradiction q201)

end Fit
end Press
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
