-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Apex.Bank.Rig

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace

variable {S : Scene} {C : Frame S} {U V : Set C.M}

variable {F : Fleet} {G I : Type} [Fintype I]

variable {J : Stencil C F G} {L : Desk C I G}

open Virtual Chip Filter Theater Sheet

variable {K P α : Type} [Field K] [NormedField P] [Finite α] [Nonempty α] {v : K →+* P}
variable {W : World S v α} {T : Theater S v α}

variable {N : Lens J}

namespace Reel

def coverFee (a : Pitch N) := ∑ s, a s * C.mass (N.span s)

lemma coverFee_flat {d : ℝ} (dn : 0 ≤ d) (N : Lens J) :
    coverFee (N := N) (fun _ => d) ≤ ∑ s, d*C.mass (J.D s) := by
  rw [coverFee,Fintype.sum_sigma]
  refine Finset.sum_le_sum (fun s _ => ?_)
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (N.x s).mass dn

variable {D : Reel T N L} {b : Log S P α} {q p : ℝ}

namespace Rig
variable (r : D.Rig b q p)

/-- Can buy tune on a net budget of x (budgeted separately: mass fee
for the slot thresholds). -/
def Ticket (_ : D.Rig b q p) (e : Edges F) (x : ℝ) (a : Pitch N) (n : Bass N) :=
  T.Reach b (x + coverFee a) (D.Tune e a n)

/-- Ask gives ticket at net Ask cost + cap: spend cap on differences. -/
lemma call (fit : J.Fits L) : r.Ticket J.has (q + L.cap)
    (fun _ => 0) (fun z => J.h z.1.1) :=
  (r.ask.drive r.diff L.win (fun i u h => (r.sound u h).diff i)
    (fun _ => fit.pos.le)).map
      (fun u h g => (r.sound u h).asked fit g.1 g.2)
      (by simp [coverFee,Desk.cap])

/-- Full gives ticket at net Full cost if slot thresholds suffice. -/
lemma bid (fit : J.Fits L) {e : Edges F} {a : Pitch N} {n : Bass N}
    (lo : ∀ s, L.d ≤ a s)
    (sum : ∀ z s t, N.Hits z s t → e z.1 s.1 t.1 → n z ≤ a s + a t) :
    r.Ticket e p a n :=
  (r.full.drive r.tone N.win (fun s u h => (r.sound u h).tone s)
    (fun s => fit.pos.le.trans (lo s))).map
      (fun _ _ g => response g.1 g.2 lo sum) le_rfl

variable {r} {x y : ℝ} {a a' a'' : Pitch N} {n n' n'' : Bass N}

/-- Halfway tune on halfway net budget. Core convexity step. -/
lemma Ticket.mid {e : Edges F}
    (h : r.Ticket e x a n) (h' : r.Ticket e y a' n')
    (ma : ∀ s, a'' s = (a s + a' s)/2)
    (mn : ∀ z, n'' z = (n z + n' z)/2) :
    r.Ticket e ((x+y)/2) a'' n'' := by
  have eq : coverFee a'' = (coverFee a + coverFee a')/2 := by
    unfold coverFee
    rw [←Finset.sum_add_distrib,Finset.sum_div]
    exact Finset.sum_congr rfl (fun _ _ => by rw [ma]; ring)
  rw [Ticket,eq,←add_div,add_add_add_comm]
  refine Reach.mid h h' ?_ r.finite
  refine .and (.all (fun i => (r.diff i).trio _ _ _ (by ring)))
    (.and (.all (fun s => (r.tone s).trio _ _ _ (ma s)))
          (.all (fun z => (r.note e z).trio _ _ _ (mn z))))

lemma Ticket.swap (t : r.Ticket J.has x a n) (g : J.Good)
    (hi : ∀ z s t, N.Hits z s t → J.has z.1 s.1 t.1 →
      ¬Fleet.kept z.1 s.1 t.1 → n z ≤ a s + a t) :
    r.Ticket Fleet.kept x a n :=
  Reach.map t (fun _ _ h => h.swap g hi) le_rfl

/-- Flat kept ticket pays payoff plus Full cost: use flash;
its baseline covers the mass fee. -/
lemma Ticket.redeem {d : ℝ} {k : F.I → ℝ}
    (t : r.Ticket Fleet.kept x (fun _ => d) (fun z => 2*d+k z.1.1))
    (g : J.Good) (one : 1 ≤ d) (le : L.d ≤ d) (ok : ∀ i, 0 ≤ k i) :
    p + F.payoff J.R J.q k ≤ x := by
  have earn := r.finish g one ok (Reach.map t
    (fun u h win => win.flash g (r.sound u h) le) le_rfl)
  linarith only [earn,coverFee_flat (zero_le_one.trans one) N]

variable (r) {δ : ℝ}

/-- First midpoint. Mix Ask ticket with a Full ticket pitched
by doubling Focus scores (less slack on outputs). At midpoint the score gap lets us
switch to kept terms for free. -/
lemma opening (A : N.Focus L.d δ) (g : J.Good) (fit : J.Fits L) :
    r.Ticket Fleet.kept ((q+L.cap+p)/2) A.a (fun z => A.b z + J.h z.1.1/2 - δ) := by
  have b : r.Ticket J.has p (fun s => 2*A.a s) (fun z => 2*A.b z-2*δ) := by
    refine r.bid fit (fun s => by (set_option backward.isDefEq.respectTransparency false in
                                   have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   have qq7 := fun (qq1 : ¬L.d ≤ 2 * A.a s) => have qq3 : (0 : ℝ) < L.d := ((Stencil.Fits.pos fit) :); have qq4 : ((2 * A.a s) : ℝ) < L.d := ((not_le.mp qq1) :);
                                     have qq5 : (L.d : ℝ) ≤ (A.a s) := ((@Lens.Focus.lo S C F G J N L.d δ A s) :); (lt_irrefl _ (by linear_combination qq3 + qq4 + 2 * qq5 : (0 : ℝ) < 0) :)
                                   exact Classical.byContradiction qq7)) (fun z s t hit has => ?_)
    by_cases h : Fleet.kept z.1 s.1 t.1
    · (set_option backward.isDefEq.respectTransparency false in
       have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have qq3 := @Lens.Focus.equal _ _ _ _ _ _ L.d δ A _ _ _ hit h
       have qq6 := @Cash.Rules.abs_rule ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (A.a s + A.a t - A.b z)
       have qq9 := fun (qq1 : ¬2 * A.b z - 2 * δ ≤ 2 * A.a s + 2 * A.a t) => have qq4 : ((|A.a s + A.a t - A.b z|) : ℝ) ≤ δ := (qq3 :); have qq5 : ((2 * A.a s + 2 * A.a t) : ℝ) < (2 * A.b z - 2 * δ) := ((not_le.mp qq1) :);
         have qq7 : ((-(A.a s + A.a t - A.b z)) : ℝ) ≤ (|A.a s + A.a t - A.b z|) := ((And.left (And.right (And.right qq6))) :); (lt_irrefl _ (by linear_combination qq4 + (1 / 2) * qq5 + qq7 : (0 : ℝ) < 0) :)
       exact Classical.byContradiction qq9)
    (set_option backward.isDefEq.respectTransparency false in
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have qq5 := @Lens.Focus.high _ _ _ _ _ _ L.d δ A _ _ _ hit has h
     have qq8 := fun (qq1 : ¬2 * A.b z - 2 * δ ≤ 2 * A.a s + 2 * A.a t) => have qq3 : (0 : ℝ) < L.d := ((Stencil.Fits.pos fit) :); have qq4 : ((2 * A.a s + 2 * A.a t) : ℝ) < (2 * A.b z - 2 * δ) := ((not_le.mp qq1) :);
       have qq6 : ((A.b z + L.d - δ) : ℝ) ≤ (A.a s + A.a t) := (qq5 :); (lt_irrefl _ (by linear_combination qq3 + (1 / 2) * qq4 + qq6 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction qq8)
  refine Ticket.swap ((r.call fit).mid b (fun _ => by ring) (fun _ => by ring))
    g (fun z s t hit has off => ?_)
  (set_option backward.isDefEq.respectTransparency false in
   have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have qq4 := @Lens.Focus.high _ _ _ _ _ _ L.d δ A _ _ _ hit has off
   have qq9 := fun (qq1 : ¬A.b z + J.h z.fst.fst / 2 - δ ≤ A.a s + A.a t) => have qq3 : ((J.h z.fst.fst) : ℝ) ≤ L.d := ((Stencil.Fits.low fit z.fst.fst) :); have qq5 : ((A.b z + L.d - δ) : ℝ) ≤ (A.a s + A.a t) := (qq4 :);
     have qq6 : ((A.a s + A.a t) : ℝ) < (A.b z + J.h z.fst.fst / 2 - δ) := ((not_le.mp qq1) :); have qq7 : (0 : ℝ) < L.d := ((Stencil.Fits.pos fit) :); (lt_irrefl _ (by linear_combination qq3 + 2 * qq5 + 2 * qq6 + qq7 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction qq9)

include r in
/-- Second midpoint. Near equality on kept terms lets us use negated
scores (plus shift) on a second Full ticket. Thus reach a flat ticket
and redeem; the Ask thresholds now contribute to the payoff. -/
lemma settle (A : N.Focus L.d δ) (g : J.Good) (fit : J.Fits L)
    (ok : ∀ i, 0 ≤ J.h i / 4 - δ) :
    p + 4 * F.payoff J.R J.q (fun i => J.h i / 4 - δ) ≤ q + L.cap := by
  obtain ⟨m,h⟩ := (finite_range A.a).bddAbove
  let d := max m (max L.d 1)
  have big : m ≤ d := le_max_left ..
  have one : 1 ≤ d := le_max_of_le_right (le_max_right ..)
  have le : L.d ≤ d := le_max_of_le_right (le_max_left ..)
  have b : r.Ticket Fleet.kept p (fun s => 2*d-A.a s) (fun z => 4*d-A.b z-δ) := by
    refine r.bid fit (fun s => ?_) (fun z s t hit kept => ?_)
    · linarith only [show A.a s ≤ m from h ⟨s,rfl⟩,big,le]
    (set_option backward.isDefEq.respectTransparency false in
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have qq4 := @Lens.Focus.equal _ _ _ _ _ _ L.d δ A _ _ _ hit kept
     have qq6 := @Cash.Rules.abs_rule ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (A.a s + A.a t - A.b z)
     have qq10 := fun (qq1 : ¬4 * d - A.b z - δ ≤ 2 * d - A.a s + (2 * d - A.a t)) => have qq5 : ((|A.a s + A.a t - A.b z|) : ℝ) ≤ δ := (qq4 :); have qq7 : ((A.a s + A.a t - A.b z) : ℝ) ≤ (|A.a s + A.a t - A.b z|) := ((And.left
       (And.right qq6)) :); have qq8 : ((2 * d - A.a s + (2 * d - A.a t)) : ℝ) < (4 * d - A.b z - δ) := ((not_le.mp qq1) :); (lt_irrefl _ (by linear_combination qq5 + qq7 + qq8 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction qq10)
  have earned := Ticket.redeem ((r.opening A g fit).mid b
    (fun _ => by ring) (fun _ => by ring)) g one le ok
  linarith only [earned]

end Rig
end Reel
end OAI.NumberTheory.EllipticRank.Apex
