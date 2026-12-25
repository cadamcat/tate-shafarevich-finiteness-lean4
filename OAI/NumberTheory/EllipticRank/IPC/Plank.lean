-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.IPC.Split
public import OAI.NumberTheory.EllipticRank.IPC.Diagonal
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

namespace Stage

variable {T : D.Stage} {α β : Shape P.g} {f : E.Seat D.machine.fuel}

lemma Safe.wire_equiv (R : D.Ready) (g : T.Safe) (m : f.root ∉ T.τ.roots)
    {x y : E.Ω → α.Label} (ty : D.machine.Typed _ x)
    (lx : T.τ.Live T.foot x) (ly : T.τ.Live T.foot y)
    (u : α.Hom β) (ι : Function.Injective u) :
    T.wireAt f x y ≤ T.wireAt f (I := β)
      (fun w r => u (x w r)) (fun w r => u (y w r)) := by
  let U (z : α.Label) : β.Label := fun r => u (z r)
  let Z := y - D.machine.T f α x
  have z : Mist (U ∘ Z) (U ∘ y - D.machine.T f β (U ∘ x)) := by
    have e : U ∘ Z = U ∘ y - U ∘ D.machine.T f α x :=
      funext fun _ => funext fun _ => map_sub u _ _
    rw [e]; exact (Mist.refl _).sub (R.T_map f ty u).symm
  have L := Live.map (burn_live R (f := f) ty ly lx) U
  refine le_trans ?_ (z.H (g.burn m) L
    (burn_live R (R.works.typed_map ty u) (Live.map ly U) (Live.map lx U))).le
  exact (g.burn m).H_mono L (fun _ _ e => funext fun r => ι (congrFun e r))

variable (a : Bundle P.W α) (nh : a.l.All fun t => t.stamp.hero = false)
include nh

lemma Sound.bundle (R : D.Ready) (g : T.Sound) (x y : D.Draw a.slots)
    (mx : x.box ⊆ T.box) (my : y.box ⊆ T.box) (d : Disjoint x.box y.box)
    (m : f.root ∉ T.τ.roots) :
    T.wireAt f (y.beam a) (x.beam a) ≤ wr a + we a := by
  have ty := y.typed_beam a R g.toSafe my
  have lx := x.live_beam a mx
  have ly := y.live_beam a my
  let U (z : α.Label) : (a.l.bundle P.W).Label := fun r => a.coords (z r)
  refine (g.toSafe.wire_equiv R m ty ly lx a.coords.toLinearMap a.coords.injective).trans
    ((g.toSafe.wire_pi R m (R.works.typed_map ty a.coords.toLinearMap)
      (Live.map ly U) (Live.map lx U)).trans ?_)
  rw [wr,we,SlotList.total,SlotList.total,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have e (z : D.Draw a.slots) :
      cell (fun w r => a.coords.toLinearMap (z.beam a w r)) i = z.sig i :=
    funext fun w => funext fun r => z.beam_coord a i w r
  rw [e,show cell (U ∘ x.beam a) i = _ from e x]
  exact g.absorb (nh i) (mx (x.mem i)) (my (y.mem i))
    (fun h => Finset.disjoint_left.mp d (x.mem i) ((show y.atTicket i = x.atTicket i from h.symm) ▸ y.mem i)) f m

lemma Sound.bundle_diag (R : D.Ready) (g : T.Sound) (v : α.vol ≤ P.s.M)
    (x y z : D.Draw a.slots) (mx : x.box ⊆ T.box) (my : y.box ⊆ T.box) (mz : z.box ⊆ T.box)
    (dx : Disjoint x.box z.box) (dy : Disjoint y.box z.box) :
    T.τ.H T.foot (x.beam a - y.beam a) ≤ wr a + 3 * we a + 7 * P.s.fee α.vol := by
  have j := z.slide_good a g.toSafe mz 0
  refine (j.H_frame g.good
    (Live.map₂ (x.live_beam a mx) (y.live_beam a my) (· - ·))
    (.le (z.reset a mz))).trans ?_
  refine (R.triangle (by (set_option backward.isDefEq.respectTransparency false in
                          let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                          let q3 := Cash.Proof.pre (Scale.H P.s) 1 Cash.Proof.eps
                          have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Scale.H P.s)) q4
                          have q6 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Shape.vol α) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                          have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Shape.vol α)) q5 q6
                          have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Shape.vol α) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Shape.vol α)) q9
                          have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast P.s.M)) q10 (@Cash.Proof.ajs ℝ _ _ _)
                          have q12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 v
                          have q14 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                          have q15 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q14
                          have q16 := Grains.Proof.lower _ _ _ q15 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                          have q17 := Grains.Proof.lower _ _ _ q16 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                          have q18 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                          have q19 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                          have q20 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q17 q18) (Grains.Proof.head _ _ _ _ q19)
                          have q21 := Grains.Proof.lower _ _ _ q20 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q19))
                          have q22 := Grains.Proof.lower _ _ _ q21 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q19)))
                          have q23 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q19)))
                          have q24 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q19)))
                          have q25 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q22 q23) (Grains.Proof.head _ _ _ _ q24) 0 1 _ 1 _ _ (Grains.Proof.nil (Scale.H P.s)) rfl
                          have q26 := Grains.Proof.step _ _ _ q22 q23 0 0 _ 1000000 Cash.Proof.eps q3 q25 rfl
                          have q27 := Grains.Proof.step _ _ _ q21 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q19))) 0 0 _ 1000000000000 Cash.Proof.eps q3 q26 rfl
                          have q28 := Grains.Proof.step _ _ _ q20 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q19)) 0 0 _ 1000000000000000000 Cash.Proof.eps q3 q27 rfl
                          have q29 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q17 q18) (Grains.Proof.head _ _ _ _ q19) 1 0 _ 999999999999999999999999 Cash.Proof.eps q3 q28 rfl
                          let q30 : ℝ := Cash.Proof.pre (Nat.cast P.s.M) 1 Cash.Proof.eps
                          have q31 := Grains.Proof.step _ _ _ q17 q18 0 0 _ 63999999999999999999999936 q30 q3 q29 rfl
                          have q32 := Grains.Proof.step _ _ _ q16 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                            (Scale.grain P.s))))) 0 0 _ 2047999999999999999999997952 q30 q3 q31 rfl
                          have q33 := Grains.Proof.step _ _ _ q15 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65535999999999999999999934464 q30 q3 q32 rfl
                          have q34 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 65535999999999999999999934464 q30 q3 q33 rfl
                          have q35 := Grains.Proof.repay 1000000 65535999999999999999999934464 13 q30 q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (Cash.Proof.leaf
                            ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q30)) (Grains.Proof.b_one 1000000 rfl) q34 rfl (@Cash.Proof.ajs ℝ _ _ _)
                          have q36 := @Cash.Proof.hpos ℝ q2 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                          have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                            (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@Cash.Proof.epsR ℝ q2 q3) rfl
                          have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                            (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q30) rfl
                          let q39 := Cash.Proof.leaf ⟨0, 1, 0⟩ q30
                          have q40 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q3) q39
                          have q41 := Cash.Proof.hmul _ _ _ _ _ q35 q36 (Cash.Proof.mulL _ _ _ _ _ _ q37 q38 q40)
                          have q42 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q22 q23) (Grains.Proof.head _ _ _ _ q24)
                          have q43 := Grains.Proof.pre_pos _ 1 _ q42 Grains.Proof.eps_pos
                          have q44 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q43 rfl
                          have q45 := @Cash.Proof.aLeaf ℝ q2 q3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                            (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                          have q46 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) q39
                          have q47 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q41 q44 (Cash.Proof.left0 _ _ _ _ _ q45 q46)
                          have q49 := fun (q1 : ¬Shape.vol α ≤ Scale.H P.s) => have q8 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q7 (Cash.Proof.negLE _ _ _ q1) :); have q13 := (Cash.Proof.hadd _ _ _ _ _ q8 q12
                            (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q9 (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _)) :); have q48 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q13 q47 (@Cash.Proof.both ℝ _ _ _ _ q39 _ _ _
                            (@Cash.Proof.cLeaf ℝ _ q3 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q30 _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q48 :)
                          exact Classical.byContradiction q49))
    (x.typed_beam a R g.toSafe mx) (y.typed_beam a R g.toSafe my) j
    (T.base_stamp _) rfl (.le (x.at_side a mx dx)) (.le (y.at_side a my dy)) T.fuel_fresh).trans ?_
  have B (u : D.Draw a.slots) (mu : u.box ⊆ T.box) (d : Disjoint u.box z.box) :
      (T.Fueled T.fuel).H (T.base z.box + tap (z.beam a) + tap T.fuel.sym)
        (z.beam a - D.machine.T T.fuel _ (u.beam a)) ≤ wr a + we a := by
    refine le_trans ?_ (g.bundle a nh R z u mz mu d.symm T.fuel_fresh)
    apply (g.toSafe.burn T.fuel_fresh).H_frame (T.fuel.add_good j T.fuel_fresh _)
    · exact (burn_live R (u.typed_beam a R g.toSafe mu)

        (z.live_beam a mz) (u.live_beam a mu)).up (add_le_add (z.reset a mz) le_rfl)
    · exact .le (add_le_add (Test.both (T.base_le _) (z.at_zero a mz)) le_rfl)
  refine (add_le_add (add_le_add (add_le_add (B _ mx dx) (B _ my dy))
    (z.slide_price a g mz (by norm_num))) le_rfl).trans ?_
  exact le_of_eq (by ring)

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
