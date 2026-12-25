-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.LEX.Deploy
public import OAI.NumberTheory.EllipticRank.LEX.Trampoline
public import OAI.NumberTheory.EllipticRank.LEX.Skim

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

namespace Trampoline
open Trace
variable {X Y F : Type} [AddCommGroup X] [AddCommGroup Y]
  {fuel : Station E.C F} {f : E.Seat fuel} {p : Station E.C X}
  {x : E.Ω → X} {y : E.Ω → Y} {yp : E.Seat p → E.Ω → Y}
  {m b cap loss ε : ℝ} {A : Exact E.Ω}

/-- Simultaneous pad move: upgrade x, and simultaneously upgrade the spectator
z and its translate. The second bid is an appropriate unit advance of z. -/
lemma joint (h : Trampoline f p x y yp m b cap loss ε) (z : E.Seat p)
    {τ : E.Trace} {u v}
    (l : τ.Bid none (A + tap x + tap f.sym m + tap y (1+b) + tap z.sym) u)
    (r : τ.Bid none (A.stamp 0 + tap x + tap f.sym + tap z.sym 1) v) :
    τ.Bid none
      (A + tap x 1 + tap f.sym m + tap z.sym 1 + tap (yp z) (2+b))
      (u + cap + ε + (v + ε)) := by
  have i := l.use (h.copy z _) (Test.tap_add (by (set_option backward.isDefEq.respectTransparency false in
                                                  have q1 := Test.subright A (@le_refl (Exact (Ω E)) Test.instPreorder (tap x))
                                                  have q2 := Test.subleft (tap y (1 + b)) (Test.subleft (tap (Seat.sym f) m) q1)
                                                  exact Test.subleft (tap (Seat.sym z)) q2)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                  have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym z))
                                                                                                  exact Test.subright (A + tap x + tap (Seat.sym f) m + tap y (1 + b)) q1)))
  have j := i.use (h.forward z _) (by (set_option backward.isDefEq.respectTransparency false in
                                       rename_i qi1 _
                                       have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym f) m)
                                       have q2 := Test.subleft (tap y (1 + b)) (Test.subright (A + tap x) q1)
                                       have q3 := Test.subleft (tap (x + Seat.sym z) 1) (Test.subleft (tap (Seat.sym z)) q2)
                                       exact Test.both (@Test.subright _ _ _ _ _ (@le_refl _ _ _)) q3))
  have left : τ.Bid none
      (A + tap (x + z.sym) 1 + tap f.sym m + tap z.sym + tap (yp z) (1+b))
      (u + cap + ε) :=
    j.down (Test.both (by (set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1 qi2
                           have q1 := Test.subleft (tap x) (@le_refl (Exact (Ω E)) Test.instPreorder A)
                           have q2 := Test.subleft (tap y (1 + b)) (Test.subleft (tap (Seat.sym f) m) q1)
                           have q3 := Test.subleft (tap (x + Seat.sym z) 1) (Test.subleft (tap (Seat.sym z)) q2)
                           let q4 := tap (y + yp z) (1 + b)
                           have q5 := Test.both (Test.subleft q4 q3) (@Test.subleft _ _ _ _ q4 (@Test.subright _ _ _ _ _ (@le_refl _ _ _)))
                           have q6 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym f) m)
                           have q7 := Test.subleft (tap y (1 + b)) (Test.subright (A + tap x) q6)
                           have q8 := Test.subleft (tap (x + Seat.sym z) 1) (Test.subleft (tap (Seat.sym z)) q7)
                           have q9 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym z))
                           have q10 := Test.subright (A + tap x + tap (Seat.sym f) m + tap y (1 + b)) q9
                           have q11 := Test.subleft q4 (Test.subleft (tap (x + Seat.sym z) 1) q10)
                           exact Test.both (Test.both q5 (Test.subleft q4 q8)) q11)) (Test.tap_of_sum y (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                             rename_i qi1 qi2
                                                                                                             have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (y + yp z) (1 + b))
                                                                                                             exact Test.subright (A + tap x + tap (Seat.sym f) m + tap y (1 + b) + tap (Seat.sym z) + tap (x + Seat.sym z) 1) q1)) (by 
                                                                                      (set_option backward.isDefEq.respectTransparency false in
                                                                                       rename_i qi1 qi2
                                                                                       have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap y (1 + b))
                                                                                       have q2 := Test.subright (A + tap x + tap (Seat.sym f) m) q1
                                                                                       have q3 := Test.subleft (tap (x + Seat.sym z) 1) (Test.subleft (tap (Seat.sym z)) q2)
                                                                                       exact Test.subleft (tap (y + yp z) (1 + b)) q3))))

  have right := r.use (h.up z _) (by (set_option backward.isDefEq.respectTransparency false in
                                      have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym z) 1)
                                      have q2 := Test.subright (Test.stamp A 0 + tap x + tap (Seat.sym f)) q1
                                      have q3 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym f))
                                      have q4 := Test.subleft (tap (Seat.sym z) 1) (Test.subright (Test.stamp A 0 + tap x) q3)
                                      exact Test.both q2 q4))
  let B := A.stamp 0 + tap x + tap f.sym + tap z.sym 1 +
    tap (yp z) 1 + tap (x + z.sym)
  have right' : τ.Bid none B (v + ε) :=
    right.down (Test.both le_rfl (Test.tap_add (by (set_option backward.isDefEq.respectTransparency false in
                                                    have q1 := Test.subright (Test.stamp A 0) (@le_refl (Exact (Ω E)) Test.instPreorder (tap x))
                                                    have q2 := Test.subleft (tap (Seat.sym z) 1) (Test.subleft (tap (Seat.sym f)) q1)
                                                    exact Test.subleft (tap (yp z) 1) q2)) (by (suffices q0 : @LE.le ℝ _ 0 1 from (by
                                                                                                   set_option backward.isDefEq.respectTransparency false in
                                                                                                   have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym z) 1)
                                                                                                   have q2 := Test.subright (Test.stamp A 0 + tap x + tap (Seat.sym f)) q1
                                                                                                   exact Test.subtap (Test.subleft (tap (yp z) 1) q2) q0)); norm_num)))
  apply left.stitch right'
  refine Test.Stitch.down
    (T := A + tap f.sym m + tap z.sym 1 + tap (x + z.sym) 1 + tap (yp z) (2+b))
    (by (focus (suffices q00 : (m ≤ m + 0) ∧ (@LE.le ℝ _ 1 (0 + 1)) ∧ (@LE.le ℝ _ 1 (1 + 0)) ∧ (2 + b ≤ 1 + b + 1) from (by
            obtain ⟨q0, q01, q02, q03⟩ := q00
            set_option backward.isDefEq.respectTransparency false in
            rename_i qi1 _
            have q1 := Test.subleft (tap (x + Seat.sym z) 1) (@le_refl (Exact (Ω E)) Test.instPreorder A)
            have q2 := Test.subleft (tap (Seat.sym z)) (Test.subleft (tap (Seat.sym f) m) q1)
            let q3 := tap (yp z) (1 + b)
            have q4 := @le_refl (Test plain (Ω E)) Test.instPreorder (Test.stamp A 0)
            have q5 := Test.subleft (tap (Seat.sym f)) (Test.subleft (tap x) q4)
            have q6 := Test.subleft (tap (yp z) 1) (Test.subleft (tap (Seat.sym z) 1) q5)
            let q7 := tap (x + Seat.sym z)
            have q8 := Test.Stitch.retain_plain (Test.subleft q3 q2) (Test.subleft q7 q6)
            have q9 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym f) m)
            have q10 := Test.subleft (tap (Seat.sym z)) (Test.subright (A + tap (x + Seat.sym z) 1) q9)
            have q11 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym f))
            have q12 := Test.subleft (tap (Seat.sym z) 1) (Test.subright (Test.stamp A 0 + tap x) q11)
            have q13 := Test.subleft q7 (Test.subleft (tap (yp z) 1) q12)
            have q14 := Test.Stitch.add q8 (Test.Stitch.tap _ _ (Test.subleft q3 q10) q13 q0)
            have q15 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym z) 1)
            have q16 := Test.subright (Test.stamp A 0 + tap x + tap (Seat.sym f)) q15
            have q17 := Test.subleft q7 (Test.subleft (tap (yp z) 1) q16)
            have q18 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym z))
            have q19 := Test.subright (A + tap (x + Seat.sym z) 1 + tap (Seat.sym f) m) q18
            have q20 := Test.Stitch.tap _ _ (Test.subleft q3 q19) q17 q01
            have q21 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (x + Seat.sym z) 1)
            have q22 := Test.subleft (tap (Seat.sym f) m) (Test.subright A q21)
            have q23 := Test.subleft q3 (Test.subleft (tap (Seat.sym z)) q22)
            have q24 := Test.subright (Test.stamp A 0 + tap x + tap (Seat.sym f) + tap (Seat.sym z) 1 + tap (yp z) 1) (@le_refl (Exact (Ω E)) Test.instPreorder q7)
            have q25 := Test.Stitch.add (Test.Stitch.add q14 q20) (Test.Stitch.tap _ _ q23 q24 q02)
            have q26 := Test.subright (A + tap (x + Seat.sym z) 1 + tap (Seat.sym f) m + tap (Seat.sym z)) (@le_refl (Exact (Ω E)) Test.instPreorder q3)
            have q27 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (yp z) 1)
            have q28 := Test.subright (Test.stamp A 0 + tap x + tap (Seat.sym f) + tap (Seat.sym z) 1) q27
            have q29 := Test.Stitch.tap _ _ q26 (Test.subleft q7 q28) q03
            exact Test.Stitch.add q25 q29); refine ⟨?_, ?_, ?_, ?_⟩)) <;> linarith only) ?_
  exact Test.both (Test.both (Test.both (Test.both (by (set_option backward.isDefEq.respectTransparency false in
                                                        rename_i qi1 _
                                                        have q1 := Test.subleft (tap (Seat.sym f) m) (@le_refl (Exact (Ω E)) Test.instPreorder A)
                                                        have q2 := Test.subleft (tap (x + Seat.sym z) 1) (Test.subleft (tap (Seat.sym z) 1) q1)
                                                        have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                        exact Test.subleft (tap (yp z) (2 + b)) q2))
    (Test.tap_of_add z.sym (by (set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1 _
                                have q1 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                have q2 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (x + Seat.sym z) 1)
                                have q3 := Test.subright (A + tap (Seat.sym f) m + tap (Seat.sym z) 1) q2
                                exact Test.subleft (tap (yp z) (2 + b)) q3)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                  rename_i qi1 _
                                                                                  have q1 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                  have q2 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym z) 1)
                                                                                  have q3 := Test.subleft (tap (x + Seat.sym z) 1) (Test.subright (A + tap (Seat.sym f) m) q2)
                                                                                  exact Test.subleft (tap (yp z) (2 + b)) q3)))) (by 
                                                     (set_option backward.isDefEq.respectTransparency false in
                                                      rename_i qi1 _
                                                      have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym f) m)
                                                      have q2 := Test.subleft (tap (Seat.sym z) 1) (Test.subright A q1)
                                                      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                      exact Test.subleft (tap (yp z) (2 + b)) (Test.subleft (tap (x + Seat.sym z) 1) q2)))) (by 
                                                                (set_option backward.isDefEq.respectTransparency false in
                                                                 rename_i qi1 _
                                                                 have q1 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                 have q2 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym z) 1)
                                                                 have q3 := Test.subleft (tap (x + Seat.sym z) 1) (Test.subright (A + tap (Seat.sym f) m) q2)
                                                                 exact Test.subleft (tap (yp z) (2 + b)) q3))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                    rename_i qi1 _
                                                                                                                    have q1 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                                    have q2 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (yp z) (2 + b))
                                                                                                                    exact Test.subright (A + tap (Seat.sym f) m + tap (Seat.sym z) 1 + tap (x + Seat.sym z) 1) q2))

lemma bounce (h : Trampoline f p x y yp m b cap loss ε) :
    Bounce f x y m b (loss + 3*ε) := by
  classical
  intro τ fresh A g
  let ρ := τ.enlarge {f.root}
  let M := A + tap x + tap f.sym m + tap y (1+b)
  have base : ρ.Good M := by
    refine (f.add_good g fresh m).tap ((h.xknown _).trans ?_) _
    exact .blind (by simp only [tap,Test.add_stamp,Test.exact_stamp]; (set_option backward.isDefEq.respectTransparency false in
                                                                       have q1 := @le_refl (Test plain (Ω E)) Test.instPreorder (Test.exact 0 x)
                                                                       have q2 := Test.subleft (Test.exact 0 (Seat.sym f)) (Test.subright (Test.stamp A 0) q1)
                                                                       have q3 := @le_refl (Test plain (Ω E)) Test.instPreorder (Test.exact 0 (Seat.sym f))
                                                                       have q4 := Test.subright (Test.stamp A 0 + Test.exact 0 x) q3
                                                                       exact Test.both q2 q4))
  obtain ⟨z,out⟩ := Seat.exists_fresh p ρ.roots
  let σ := ρ.enlarge {z.root}
  let c := E.rate p
  let e := E.rate fuel

  -- Starting bid with free spectator.
  have startBid : σ.Bid none (M + tap z.sym) (ρ.p M) := by
    simpa [z.add_p base out] using (z.add_good base out 0).bid

  -- Bids used for advancing and retracting.
  have shift (d s) : σ.Bid none
      (A.stamp 0 + tap x + tap f.sym d + tap z.sym s)
      (d*e + s*c) := by
    have r := (z.add_good (f.add_good (g.stamp 0) fresh d) out s).bid
    rw [z.add_p _ out, f.add_p _ fresh,g.zero,zero_add] at r
    simpa [tap,e,c] using r
    · exact g.stamp 0
    · exact f.add_good (g.stamp 0) fresh d

  -- Joint move then retract.
  let T := tap z.sym + tap f.sym + tap (yp z) 1
  have finalBid : σ.Bid none ((A + tap x 1) + T)
      (ρ.p M + cap + 3*ε - m*e) := by
    have l := h.joint z startBid (shift 0 1)
    have r := (shift (-m) (-1)).use (h.down z _) (by (set_option backward.isDefEq.respectTransparency false in
                                                      have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym z) (-1))
                                                      have q2 := Test.subright (Test.stamp A 0 + tap x + tap (Seat.sym f) (-m)) q1
                                                      have q3 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym f) (-m))
                                                      have q4 := Test.subleft (tap (Seat.sym z) (-1)) (Test.subright (Test.stamp A 0 + tap x) q3)
                                                      exact Test.both q2 q4))
    refine (l.stitch r ?_).mono (by linarith only)
    (focus (suffices q00 : (@LE.le ℝ _ 1 (1 + 0)) ∧ (@LE.le ℝ _ 0 (1 + -1)) ∧ (0 ≤ m + -m) ∧ (1 ≤ 2 + b + -(1 + b)) from (by
        obtain ⟨q0, q01, q02, q03⟩ := q00
        set_option backward.isDefEq.respectTransparency false in
        have q1 := Test.subleft (tap x 1) (@le_refl (Exact (Ω E)) Test.instPreorder A)
        have q2 := Test.subleft (tap (Seat.sym z) 1) (Test.subleft (tap (Seat.sym f) m) q1)
        have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q4 := tap (yp z) (2 + b)
        have q5 := @le_refl (Test plain (Ω E)) Test.instPreorder (Test.stamp A 0)
        have q6 := Test.subleft (tap (Seat.sym f) (-m)) (Test.subleft (tap x) q5)
        let q7 := tap (yp z) (-(1 + b))
        have q8 := Test.subleft q7 (Test.subleft (tap (Seat.sym z) (-1)) q6)
        have q9 := @le_refl (Exact (Ω E)) Test.instPreorder (tap x 1)
        have q10 := Test.subleft (tap (Seat.sym f) m) (Test.subright A q9)
        have q11 := Test.subleft q4 (Test.subleft (tap (Seat.sym z) 1) q10)
        have q12 := Test.subright (Test.stamp A 0) (@le_refl (Exact (Ω E)) Test.instPreorder (tap x))
        have q13 := Test.subleft (tap (Seat.sym z) (-1)) (Test.subleft (tap (Seat.sym f) (-m)) q12)
        have q14 := Test.Stitch.add (Test.Stitch.retain_plain (Test.subleft q4 q2) q8) (Test.Stitch.tap _ _ q11 (Test.subleft q7 q13) q0)
        have q15 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym z) 1)
        have q16 := Test.subright (A + tap x 1 + tap (Seat.sym f) m) q15
        have q17 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym z) (-1))
        have q18 := Test.subright (Test.stamp A 0 + tap x + tap (Seat.sym f) (-m)) q17
        have q19 := Test.Stitch.tap _ _ (Test.subleft q4 q16) (Test.subleft q7 q18) q01
        have q20 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym f) m)
        have q21 := Test.subleft (tap (Seat.sym z) 1) (Test.subright (A + tap x 1) q20)
        have q22 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym f) (-m))
        have q23 := Test.subleft (tap (Seat.sym z) (-1)) (Test.subright (Test.stamp A 0 + tap x) q22)
        have q24 := Test.Stitch.tap _ _ (Test.subleft q4 q21) (Test.subleft q7 q23) q02
        have q25 := Test.Stitch.add (Test.Stitch.add q19 q24) (@Test.Stitch.tap _ _ _ Y _ _ _ _ _ _ (@Test.subright _ _ q4 q4 _ (@le_refl _ _ q4)) (@Test.subright _ _ q7 q7 _ (@le_refl _ _ q7)) q03)
        exact Test.Stitch.add q14 q25); refine ⟨?_, ?_, ?_, ?_⟩)) <;> linarith only

  -- The spectator and fuel together recover the extra charge by activation.
  have zv : z.root ∉ τ.roots ∧ f.root ≠ z.root := by
    simp [ρ] at out
    exact ⟨out.1,Ne.symm out.2⟩
  let s : Finset E.Root := {f.root,z.root}
  have d : Disjoint τ.roots s := by simp [s,fresh,zv.1]
  have σ_eq : σ = τ.enlarge s := by simp [σ,ρ,s, ← enlarge_union]
  have feet : (start s).Good (tap z.sym + tap f.sym) := by
    have a := f.add_good (z.good 0) (by simp [zv.2]) 0
    rw [start_enlarge, Finset.union_comm, Finset.singleton_union] at a
    exact a
  have r : (start s).Good T := feet.tap (h.pknown z _) _
  have act : cap ≤ (start s).p T + loss := by
    simpa [H,tap] using h.active z zv.2

  have l : τ.Good (A + tap x 1) :=
    g.transfer (.blind (by simp [tap])) (.blind (by simp [tap]))
  rw [σ_eq] at finalBid
  have price := finalBid.cold (l.enlarge r d)
  rw [l.enlarge_p r d] at price
  change _ + m*e ≤ ρ.p M + _
  linarith only [price,act]

end Trampoline
end Env
end OAI.NumberTheory.EllipticRank.LEX
