-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.PF.Compare
public import OAI.Geometry.Convex.FiniteSimplex

/-!
# Finite games

The tangency theorem in terms of a pair of games over domestic stocks;
difference inequality with the first game acting as a shared reservoir.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}


/-- Nonnegative weights on the finite set of moves, with total weight one. -/
abbrev Toss (I : Type) [Fintype I] : Type := OAI.finiteSimplex I


variable {I J : Type} [Fintype I] [Fintype J]

namespace Toss
variable (μ : Toss I)
variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

instance : FunLike (Toss I) I ℝ where
  coe μ := μ.val
  coe_injective := Subtype.val_injective

theorem total : ∑ i, μ i = 1 := μ.property.2

instance : CompactSpace (Toss I) :=
  isCompact_iff_compactSpace.mp (OAI.isCompact_finiteSimplex I)

def avg (f : I → E) := ∑ i, μ i • f i

lemma avg_congr {f g : I → E} (h : ∀ i, μ i ≠ 0 → f i = g i) :
    μ.avg f = μ.avg g :=
  Finset.sum_congr rfl fun i _ => by
    rcases eq_or_ne (μ i) 0 with z|z
    · simp [z]
    rw [h i z]

lemma const (x : E) : μ.avg (fun _ => x) = x := by
  rw [avg,← Finset.sum_smul,μ.total,one_smul]

lemma linear (p : E →ₗ[ℝ] F) (f : I → E) :
    p (μ.avg f) = μ.avg (fun i => p (f i)) := by simp [avg]

lemma add (f g : I → E) : μ.avg (fun i => f i + g i) = μ.avg f + μ.avg g := by
  simp [avg, smul_add, Finset.sum_add_distrib]

lemma sub (f g : I → ℝ) : μ.avg (fun i => f i - g i) = μ.avg f - μ.avg g := by
  simp [avg, mul_sub, Finset.sum_sub_distrib]

lemma mul (c : ℝ) (f : I → ℝ) : μ.avg (fun i => c * f i) = c * μ.avg f := by
  simp only [avg,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qi1 qi2 _
                                            let q2 := DFunLike.coe μ qi2 * (c * f qi2)
                                            let q3 := c * (DFunLike.coe μ qi2 * f qi2)
                                            let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                            have q6 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (f qi2) 1 Cash.Proof.eps)
                                            have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (DFunLike.coe μ qi2) _ _ _ 1 q6) rfl
                                            have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (DFunLike.coe μ qi2)) (@Cash.Proof.normAtom ℝ q5 (f qi2)) q7
                                            have q9 := Cash.Proof.preR (DFunLike.coe μ qi2) _ _ _ 1 (Cash.Proof.preL c _ _ _ 1 q6)
                                            have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
                                            have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 c) q8 q10
                                            have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL c _ _ _ 1 q6) rfl
                                            have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 c) (@Cash.Proof.normAtom ℝ q5 (f qi2)) q12
                                            have q14 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre c 1 (Cash.Proof.pre (f qi2) 1 Cash.Proof.eps))
                                            have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (DFunLike.coe μ qi2) _ _ _ 1 q14) rfl
                                            have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (DFunLike.coe μ qi2)) q13 q15
                                            have q17 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (DFunLike.coe μ qi2) 1 (Cash.Proof.pre c 1 (Cash.Proof.pre (f qi2) 1 Cash.Proof.eps))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q18 := Cash.Proof.normSub _ _ _ _ _ q11 (Cash.Proof.normNeg _ _ _ q16 q17) q17
                                            have q19 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ q18 q4
                                            have q22 := fun (q20 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q2 q3 _ _ _ q16 (@Cash.Proof.normNeg ℝ _ q3 _ _ q11 q17) q17) q20
                                            have q24 := @Cash.Proof.mzl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                            have q25 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q5) q24
                                            have q27 := fun (q23 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q26 := (Cash.Proof.hadd _ _ _ _ _ q23 q25 (@Cash.Proof.azl ℝ q5 Cash.Proof.z) :);
                                              (Cash.Proof.hfalse q26 :)
                                            have q30 := fun (q1 : ¬q2 = q3) => have q28 := (Or.resolve_left (Or.imp q19 q22 (Cash.Proof.neCases _ _ _ q1)) q27 :); have q29 := (Cash.Proof.hadd _ _ _ _ _ q28 (@Cash.Proof.hz ℝ q5)
                                              (@Cash.Proof.azl ℝ q5 Cash.Proof.z) :); (Cash.Proof.hfalse q29 :)
                                            exact Classical.byContradiction q30)


lemma nn (i) : 0 ≤ μ i := μ.property.1 i

lemma mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : μ.avg f ≤ μ.avg g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.nn i)

lemma le {f : I → ℝ} {c} (h : ∀ i, f i ≤ c) : μ.avg f ≤ c :=
  (μ.mono h).trans_eq (μ.const c)

lemma ge {f : I → ℝ} {c} (h : ∀ i, c ≤ f i) : c ≤ μ.avg f :=
  (μ.const c).symm.trans_le (μ.mono h)

lemma maximal {f : I → ℝ} (h : ∀ i, f i ≤ μ.avg f) {i} (hi : μ i ≠ 0) :
    ∀ j, f j ≤ f i := by
  by_contra! bad
  obtain ⟨j,hj⟩ := bad
  have hh : μ.avg f < μ.avg (fun _ => μ.avg f) :=
    Finset.sum_lt_sum
      (fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.nn i))
      ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left (hj.trans_le (h j)) ((μ.nn i).lt_of_ne hi.symm)⟩
  rw [const] at hh
  exact lt_irrefl _ hh

open scoped Classical

def point (i : I) : Toss I := OAI.finiteSimplex.vertex i

lemma point_avg (i : I) (f : I → E) : (point i).avg f = f i := by
  classical
  change (∑ j, (Pi.single i (1 : ℝ) : I → ℝ) j • f j) = f i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    rw [Pi.single_eq_of_ne h, zero_smul]
  · simp


def blend (ν : Toss I) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Toss I :=
  ⟨fun i => t * μ i + (1 - t) * ν i, by
    constructor
    · intro i
      exact add_nonneg (mul_nonneg h0 (μ.nn i))
        (mul_nonneg (sub_nonneg.mpr h1) (ν.nn i))
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, μ.total, ν.total]
      ring⟩

lemma blend_avg (ν : Toss I) (t : ℝ) (h0 h1) (f : I → E) :
    (μ.blend ν t h0 h1).avg f = t • μ.avg f + (1-t) • ν.avg f := by
  change (∑ i, (t * μ i + (1-t) * ν i) • f i) = _
  simp only [add_smul,mul_smul,avg,Finset.sum_add_distrib,Finset.smul_sum]

def bind (ν : I → Toss J) : Toss J :=
  ⟨fun j => μ.avg (fun i => ν i j),
    fun j => μ.ge (fun i => (ν i).nn j), by
      dsimp only [avg]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,Toss.total,smul_eq_mul,mul_one]⟩

lemma bind_avg (ν : I → Toss J) (f : J → E) :
    (μ.bind ν).avg f = μ.avg (fun i => (ν i).avg f) := by
  change (∑ j, (∑ i, μ i * ν i j) • f j) = _
  simp only [avg, Finset.sum_smul, mul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]

def map (g : I → J) := μ.bind (point ∘ g)

lemma map_avg (g : I → J) (f : J → E) :
    (μ.map g).avg f = μ.avg (fun i => f (g i)) := by
  simp only [map,bind_avg,Function.comp_apply,point_avg]

end Toss


abbrev Bundle (S K : Type) [Field K] := Stock (Domestic S K)

structure Game (S K : Type) [Field K] (I : Type) where
  lot : I → Bundle S K
  nn : ∀ i, 0 ≤ lot i
  score : I → ℝ

abbrev Ticket (S K : Type) [Field K] := Bundle S K →ₗ[ℝ] ℝ

def Air.ticket (a : Air K) {k : ℝ} (p : QPrice S a.v a.na k) : Ticket S K :=
  (bill (value p)).comp (ship a.embed)

lemma Air.ticket_pack (a : Air K) {k : ℝ} (p : QPrice S a.v a.na k) [Finite X]
    (L : Layout S X) {T : X → K} (h : T ≠ 0) (ht) :
    a.ticket p (lot (dpack L h ht)) = p.real L (a.σ ∘ T) := by
  rw [ticket,LinearMap.comp_apply,ship_lot,bill_lot,embed_pack,value_pack]

namespace Game

def zero (S K : Type) [Field K] : Game S K Unit where
  lot := fun _ => 0
  nn := fun _ => le_rfl
  score := fun _ => 0

variable (G : Game S K I) (H : Game S K J)

def stock (μ : Toss I) := μ.avg G.lot

lemma stock_nn (μ : Toss I) : 0 ≤ G.stock μ :=
  Finset.sum_nonneg fun i _ => smul_nonneg (μ.nn i) (G.nn i)


lemma offers : Offers G.stock :=
  Offers.sum (fun i _ => (Offers.const _).smul
    ((continuous_apply i).comp continuous_subtype_val))

lemma score_cont : Continuous fun μ : Toss I => μ.avg G.score :=
  continuous_finsetSum _ (fun i _ =>
    (((continuous_apply i).comp continuous_subtype_val).smul continuous_const))

def reward (p : Ticket S K) (i : I) := p (G.lot i) + G.score i

lemma reward_avg (p : Ticket S K) (μ : Toss I) :
    μ.avg (G.reward p) = p (G.stock μ) + μ.avg G.score := by
  rw [stock,Toss.linear,← Toss.add]; rfl

def play (p : Ticket S K) := ⨆ i, G.reward p i

lemma le_play (p : Ticket S K) (i : I) : G.reward p i ≤ G.play p :=
  le_ciSup (Set.finite_range _).bddAbove i

def winnings (a : Air K) (k : Temp P) (μ : Toss I) (ν : Toss J) : ℝ :=
  a.Q k (G.stock μ + H.stock ν) + (μ.avg G.score + ν.avg H.score)

def pot (a : Air K) (k : Temp P) : ℝ :=
  ⨆ e : Toss I × Toss J, G.winnings H a k e.1 e.2

def solo (a : Air K) (k : Temp P) (μ : Toss I) :=
  a.Q k (G.stock μ) + μ.avg G.score

lemma winnings_zero (a : Air K) (k : Temp P) (μ : Toss I) (ν : Toss Unit) :
    G.winnings (zero S K) a k μ ν = G.solo a k μ := by
  simp [winnings,solo,stock,zero,Toss.const]


private lemma auction (a : Air K) :
    Auction (fun e : Toss I × Toss J => ship a.embed (G.stock e.1 + H.stock e.2))
      (fun e => e.1.avg G.score + e.2.avg H.score) := by
  refine ⟨((G.offers.comp continuous_fst).add (H.offers.comp continuous_snd)).via _,
    fun _ => ship_nn _ (add_nonneg (G.stock_nn _) (H.stock_nn _)),
    (G.score_cont.comp continuous_fst).add (H.score_cont.comp continuous_snd), ?_⟩
  rintro ⟨μ,ν⟩ ⟨u,v⟩ t h0 h1
  refine ⟨(μ.blend u t h0 h1, ν.blend v t h0 h1), ?_, ?_⟩
  · rw [← map_smul,← map_smul,← map_add]
    simp only [stock,Toss.blend_avg,smul_add]
    rw [add_add_add_comm]
  · simp only [Toss.blend_avg,smul_eq_mul]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3
     let q2 := Toss.avg u G.score
     let q3 := Toss.avg v H.score
     let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q5 := Cash.Proof.pre (Toss.avg μ G.score) 1 Cash.Proof.eps
     have q6 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q5)
     have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
     let q8 := Cash.Proof.pre (Toss.avg ν H.score) 1 Cash.Proof.eps
     have q9 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q8)
     have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
     have q11 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 q5)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 q8))
     have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 t) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.aj ℝ _ _ _)) (Cash.Proof.mulR _ _ _ _ _ _ q7 q10 q11)
     let q13 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q14 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q13)
     have q15 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q14 rfl
     let q16 := Cash.Proof.pre q3 1 Cash.Proof.eps
     have q17 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q16)
     have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q17 rfl
     let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 q13)
     let q20 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 q16)
     have q21 := Cash.Proof.mulR _ _ _ _ _ _ q15 q18 (@Cash.Proof.ajs ℝ q4 q19 q20)
     have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q13) rfl
     have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q16) rfl
     have q24 := Cash.Proof.mulR _ _ _ _ _ _ q22 q23 (@Cash.Proof.aj ℝ _ _ _)
     let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
     let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
     have q27 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q25 q20) (Cash.Proof.node q19 q26)
     have q28 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q25 q20) (@Cash.Proof.ajs ℝ q4 q26 q19) q27
     have q29 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ t _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normNeg ℝ _ t _ _ (@Cash.Proof.normAtom ℝ q4 t) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.normAdd ℝ _ q2 q3 _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.aj ℝ _ _ _)) (Cash.Proof.mulL _ _ _ _ _ _ q24 q21 q28)
     have q30 := Cash.Proof.normAdd _ _ _ _ _ q12 q29 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q25 q20 _ _ _ (@Cash.Proof.aj ℝ _ _ q20) (@Cash.Proof.aj ℝ _ q25 _)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ t _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normNeg ℝ _ t _ _ (@Cash.Proof.normAtom ℝ q4 t) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.mulL ℝ _ _ _ q25 q25 q19 _ q22 q15 (@Cash.Proof.aj ℝ _ q25 q19))
     have q32 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normMul ℝ _ t _ _ _ _ (@Cash.Proof.normAtom ℝ q4 t) (@Cash.Proof.normAtom ℝ _ _) q7) q31 (@Cash.Proof.right1 ℝ _ q25 q19 _ _ _ (@Cash.Proof.aj ℝ _ _ q19) (@Cash.Proof.aj ℝ _ q25 _))
     have q33 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ t _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normNeg ℝ _ t _ _ (@Cash.Proof.normAtom ℝ q4 t) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.normAtom ℝ q4 q3) (@Cash.Proof.mulL ℝ _ _ _ q26 q26 q20 _ q23 q18 (@Cash.Proof.ajs ℝ _ q26 q20))
     have q34 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normMul ℝ _ t _ _ _ _ (@Cash.Proof.normAtom ℝ q4 t) (@Cash.Proof.normAtom ℝ _ _) q10) q33 (@Cash.Proof.right0 ℝ _ q20 q26 _ _ _ (@Cash.Proof.aj ℝ _ _ q20)
       (@Cash.Proof.aj ℝ _ _ q26))
     have q35 := Cash.Proof.normAdd _ _ _ _ _ q32 q34 (@Cash.Proof.both ℝ _ q25 _ _ q26 _ _ _ (@Cash.Proof.aj ℝ _ q25 _) (@Cash.Proof.left1 ℝ _ _ q19 q26 _ _ (@Cash.Proof.aj ℝ _ q19 q26) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have q36 := @Cash.Proof.cLeaf ℝ q4 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q37 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre t 1 q8) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q38 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre t 1 q16) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q39 := Cash.Proof.both _ _ _ _ _ _ _ q37 q38 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q40 := Cash.Proof.both _ _ _ _ _ _ _ q36 q39 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q41 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre t 1 q5) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q42 := @Cash.Proof.cLeaf ℝ q4 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q43 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre t 1 q13) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q44 := Cash.Proof.both _ _ _ _ _ _ _ q43 q42 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q45 := Cash.Proof.both _ _ _ _ _ _ _ q41 q44 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q46 := Cash.Proof.both _ _ _ _ _ _ _ q40 q45 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q47 := Cash.Proof.normSub _ _ _ _ _ q30 (Cash.Proof.normNeg _ _ _ q35 q46) q46
     have q50 := fun (q1 : ¬t * (Toss.avg μ G.score + Toss.avg ν H.score) + (1 - t) * (q2 + q3) ≤ t * Toss.avg μ G.score + (1 - t) * q2 + (t * Toss.avg ν H.score + (1 - t) * q3)) =>
       have q48 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q47 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q49 := (Cash.Proof.hadd _ _ _ _ _ q48 (@Cash.Proof.hz ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z) :); (Cash.Proof.hfalse q49 :)
     exact Classical.byContradiction q50)

section
variable [Nonempty I] [Nonempty J] [Fintype V] [Nonempty V] [Fintype S] [Nonempty S]
variable (a : Air K) (k : Temp P)

lemma winner :
    ∃ (p : QPrice S a.v a.na k) (μ : Toss I) (ν : Toss J),
      (∀ u v, G.winnings H a k u v ≤ G.winnings H a k μ ν) ∧
      (∀ i, G.reward (a.ticket p) i ≤ μ.avg (G.reward (a.ticket p))) ∧
      (∀ j, H.reward (a.ticket p) j ≤ ν.avg (H.reward (a.ticket p))) := by
  obtain ⟨p,⟨μ,ν⟩,hm,hr⟩ := (a.session k).supports (G.auction H a)

  change QPrice S a.v a.na k at p
  have h (u : Toss I) (v : Toss J) :
      u.avg (G.reward (a.ticket p)) + v.avg (H.reward (a.ticket p)) ≤
        μ.avg (G.reward (a.ticket p)) + ν.avg (H.reward (a.ticket p)) := by
    rw [reward_avg,reward_avg,reward_avg,reward_avg]
    rw [add_add_add_comm]
    conv_rhs => rw [add_add_add_comm]
    rw [← map_add,← map_add]
    exact hr (u,v)
  refine ⟨p,μ,ν,fun u v => hm (u,v),fun i => ?_,fun j => ?_⟩
  · simpa only [Toss.point_avg,add_le_add_iff_right] using h (.point i) ν
  · simpa only [Toss.point_avg,add_le_add_iff_left] using h μ (.point j)

lemma le_pot (μ : Toss I) (ν : Toss J) :
    G.winnings H a k μ ν ≤ G.pot H a k := by
  obtain ⟨_,u,v,h,_⟩ := G.winner H a k
  unfold pot
  apply le_ciSup (f := fun e : Toss I × Toss J => G.winnings H a k e.1 e.2) _ (μ,ν)
  exact ⟨_,by rintro _ ⟨_,rfl⟩; exact h ..⟩

lemma pot_attained : ∃ μ ν, G.pot H a k = G.winnings H a k μ ν := by
  obtain ⟨_,u,v,h,_⟩ := G.winner H a k
  exact ⟨u,v,le_antisymm (ciSup_le fun _ => h ..) (G.le_pot H a k u v)⟩


lemma solo_le (μ : Toss I) : G.solo a k μ ≤ G.pot (zero S K) a k := by
  rw [← winnings_zero _ _ _ _ (.point ())]
  exact G.le_pot ..

lemma solo_attained : ∃ μ, G.pot (zero S K) a k = G.solo a k μ := by
  obtain ⟨μ,ν,h⟩ := G.pot_attained (zero S K) a k
  exact ⟨μ,h.trans (G.winnings_zero ..)⟩

end

/-- Choose between G (extra charge b) and H. -/
def either (b : ℝ) : Game S K (I ⊕ J) where
  lot := Sum.elim G.lot H.lot
  nn := by rintro (i|j); exact G.nn _; exact H.nn _
  score := Sum.elim (fun i => G.score i - b) H.score

variable [Nonempty I] [Nonempty J] [Fintype V] [Nonempty V] [Fintype S] [Nonempty S]

/-- Difference estimate via either/or. First-game (reservoir) policy is
nearly optimal solo, exactly optimal at the witness prices. -/
lemma difference {J' : Type} [Fintype J'] [Nonempty J'] (H' : Game S K J')
    (a : Air K) (k : Temp P)
    {B : ℝ} (h : ∀ j, bulk (H.lot j) ≤ B) (h' : ∀ j, bulk (H'.lot j) ≤ B)
    {b : ℝ} (hb : b < G.pot H a k - G.pot H' a k) :
    ∃ (p : QPrice S a.v a.na k) (μ : Toss I),
      (∀ u, G.solo a k u ≤ G.solo a k μ + P.spread * B) ∧
      (∀ i, G.reward (a.ticket p) i ≤ μ.avg (G.reward (a.ticket p))) ∧
      b ≤ H.play (a.ticket p) - H'.play (a.ticket p) := by
  let M := H.either H' b
  obtain ⟨p,μ,ν,hm,hr,hν⟩ := G.winner M a k
  refine ⟨p,μ,?_,hr,?_⟩
  · intro u
    have hbnd : bulk (M.stock ν) ≤ B := by
      rw [stock,Toss.linear]
      apply ν.le
      rintro (j|j)
      · exact h j
      · exact h' j
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 _ _ qi4 qi5 _ _ qi6 _
     let q2 := solo G a k μ + Market.spread P * B
     let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q4 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre B 1 Cash.Proof.eps)
     have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Market.spread P) _ _ _ 1 q4) rfl
     have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Market.spread P)) (@Cash.Proof.normAtom ℝ q3 B) q5
     let q7 := stock M ν
     let q8 := DFunLike.coe bulk q7
     have q9 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre q8 1 Cash.Proof.eps)
     have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Market.spread P) _ _ _ 1 q9) (@Eq.refl Bool true)
     have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Market.spread P)) (@Cash.Proof.normAtom ℝ q3 q8) q10
     let q12 := Cash.Proof.pre (Market.spread P) 1 (Cash.Proof.pre q8 1 Cash.Proof.eps)
     have q13 := @Cash.Proof.cLeaf ℝ q3 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q14 := Cash.Proof.normSub _ _ _ _ _ q6 (Cash.Proof.normNeg _ _ _ q11 q13) (@Cash.Proof.ajs ℝ _ _ _)
     have q15 := @IsOrderedRing.toPosMulMono _ _ _ Real.instIsOrderedRing
     have q16 := @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ q15 hbnd (LT.lt.le (@Market.spread_pos V S P))
     have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 q16
     have q18 := @Cash.Proof.normAtom ℝ q3 (Air.Q a k (stock G μ))
     have q19 := Cash.Proof.normAdd _ _ _ _ _ q18 (@Cash.Proof.normAtom ℝ q3 (Toss.avg μ G.score)) (@Cash.Proof.ajs ℝ _ _ _)
     let q20 := Cash.Proof.pre (Air.Q a k (stock G μ)) 1 Cash.Proof.eps
     let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
     let q22 := Cash.Proof.pre (Market.spread P) 1 (Cash.Proof.pre B 1 Cash.Proof.eps)
     let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
     let q24 := Cash.Proof.pre (Toss.avg μ G.score) 1 Cash.Proof.eps
     let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
     have q26 := @Cash.Proof.aj ℝ q3 q25 (Cash.Proof.node q23 q21)
     have q27 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q21 q23) q26
     have q28 := @Cash.Proof.cLeaf ℝ q3 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q29 := @Cash.Proof.cLeaf ℝ q3 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q30 := @Cash.Proof.cLeaf ℝ q3 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q31 := Cash.Proof.both _ _ _ _ _ _ _ q29 q30 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q32 := Cash.Proof.both _ _ _ _ _ _ _ q28 q31 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q33 := Cash.Proof.normNeg q2 _ _ (Cash.Proof.normAdd _ _ _ _ _ q19 q6 q27) q32
     have q34 := @Cash.Proof.normAtom ℝ q3 (Air.Q a k (stock G u))
     have q35 := Cash.Proof.normAdd _ _ _ _ _ q34 (@Cash.Proof.normAtom ℝ q3 (Toss.avg u G.score)) (@Cash.Proof.ajs ℝ _ _ _)
     let q36 := Cash.Proof.pre (Toss.avg u G.score) 1 Cash.Proof.eps
     let q37 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
     let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ q24
     let q39 := Cash.Proof.pre (Air.Q a k (stock G u)) 1 Cash.Proof.eps
     let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
     let q41 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
     let q42 := Cash.Proof.leaf ⟨0, 1, 0⟩ q22
     let q43 := Cash.Proof.node q41 q40
     have q44 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q40 q41) (@Cash.Proof.aj ℝ q3 q42 q43)
     let q45 := Cash.Proof.node q37 q38
     have q46 := @Cash.Proof.aj ℝ q3 q45 (Cash.Proof.node q42 q43)
     have q47 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q37 q38) q44 q46
     have q49 := @Cash.Proof.normAtom ℝ q3 (DFunLike.coe (Air.height a k) q7)
     let q50 := Cash.Proof.pre (DFunLike.coe (Air.height a k) q7) 1 Cash.Proof.eps
     have q51 := Cash.Proof.preL k.val _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q50)
     have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 (@Eq.refl Bool true)
     have q53 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 k.val) q49 q52
     let q54 := Cash.Proof.pre k.val 1 q50
     have q55 := @Cash.Proof.cLeaf ℝ q3 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q56 := @Cash.Proof.normAtom ℝ q3 (Air.Q a k (stock G u + q7))
     have q57 := @Cash.Proof.cLeaf ℝ q3 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q58 := Cash.Proof.pre (Air.Q a k (stock G u + q7)) 1 Cash.Proof.eps
     let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q58
     let q60 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
     have q61 := Cash.Proof.normSub _ _ _ _ _ q56 (Cash.Proof.normNeg _ _ _ q34 q57) (@Cash.Proof.aj ℝ q3 q59 q60)
     let q62 := Cash.Proof.leaf ⟨0, 1, 0⟩ q54
     have q63 := @Cash.Proof.aj ℝ q3 q59 (Cash.Proof.node q60 q62)
     have q64 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q60 q62) q63
     have q65 := Cash.Proof.normSub _ _ _ _ _ q61 (Cash.Proof.normNeg _ _ _ q53 q55) q64
     have q66 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q65 (@And.left _ _ (@Air.Q_inc V S K _ P a k _ qi5 _ q7 (@stock_nn S K _ I _ G u) (@stock_nn S K _ _ _ M ν)))
     have q67 := @Cash.Proof.left1 ℝ _ q41 q40 q60 Cash.Proof.z q41 q57 (@Cash.Proof.azr ℝ q3 q41)
     let q68 := Cash.Proof.node q41 q62
     have q69 := @Cash.Proof.right0 ℝ _ q60 q62 q43 q41 q68 q67 (@Cash.Proof.aj ℝ q3 q41 q62)
     let q70 := Cash.Proof.node q42 q59
     have q71 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q42 q59) q69 (@Cash.Proof.aj ℝ q3 q70 q68)
     have q72 := @Cash.Proof.aj ℝ q3 q45 (Cash.Proof.node q70 q68)
     have q74 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Toss.avg u G.score)) (@Cash.Proof.normAtom ℝ q3 (Toss.avg ν M.score)) (@Cash.Proof.aj ℝ _ q37 _)
     let q75 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Toss.avg ν M.score) 1 Cash.Proof.eps)
     have q76 := @Cash.Proof.aj ℝ q3 q37 (Cash.Proof.node q75 q59)
     have q77 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q59 q75) q76
     have q78 := @Cash.Proof.cLeaf ℝ q3 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q79 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Toss.avg ν M.score) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q80 := @Cash.Proof.cLeaf ℝ q3 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q81 := Cash.Proof.leaf ⟨0, 1, 0⟩ q58
     have q82 := @Cash.Proof.both ℝ _ q75 q59 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Toss.avg ν M.score) 1 Cash.Proof.eps)) q81 Cash.Proof.z Cash.Proof.z Cash.Proof.z q79 q80 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q83 := Cash.Proof.both _ _ _ _ _ _ _ q78 q82 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q84 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q56 q74 q77) q83
     let q85 := Cash.Proof.leaf ⟨0, 1, 0⟩ q36
     let q86 := Cash.Proof.pre (Air.Q a k (stock G μ + q7)) 1 Cash.Proof.eps
     let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ q86
     have q88 := Cash.Proof.left0 _ _ _ _ _ q79 (@Cash.Proof.azl ℝ q3 q87)
     have q89 := Cash.Proof.right0 _ _ _ _ _ q88 (@Cash.Proof.aj ℝ q3 q87 q81)
     have q90 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q85 q25) (Cash.Proof.node q87 q81)
     have q91 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q25 q85) q89 q90
     have q92 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAdd ℝ _ _ _ q25 _ _ (@Cash.Proof.normAtom ℝ q3 (Toss.avg μ G.score)) (@Cash.Proof.normAtom ℝ _ _)
       (@Cash.Proof.aj ℝ _ q25 _)) (@Cash.Proof.right1 ℝ _ q25 _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ q25 _))) q84 q91
     have q93 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q92 (hm u ν)
     have q94 := Cash.Proof.normAdd _ _ _ _ _ q53 q11 (@Cash.Proof.ajs ℝ _ _ _)
     have q95 := @Cash.Proof.normAtom ℝ q3 (Air.Q a k (stock G μ + q7))
     have q96 := Cash.Proof.normSub _ _ _ _ _ q95 (Cash.Proof.normNeg _ _ _ q18 q30) (@Cash.Proof.aj ℝ q3 q87 q41)
     have q97 := @Cash.Proof.cLeaf ℝ q3 q86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q98 := @Cash.Proof.cLeaf ℝ q3 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q99 := Cash.Proof.leaf ⟨0, 1, 0⟩ q86
     have q100 := @Cash.Proof.both ℝ _ q87 q41 q99 q21 Cash.Proof.z Cash.Proof.z Cash.Proof.z q97 q98 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     let q101 := Cash.Proof.leaf ⟨1, 0, 0⟩ q54
     let q102 := Cash.Proof.node q21 q101
     have q103 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q101 q21) (@Cash.Proof.aj ℝ q3 q99 q102)
     let q104 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
     have q105 := @Cash.Proof.aj ℝ q3 q104 (Cash.Proof.node q99 q102)
     have q106 := Cash.Proof.normSub _ _ _ _ _ q94 (Cash.Proof.normNeg _ _ _ q96 q100) (Cash.Proof.left1 _ _ _ _ _ q103 q105)
     have q107 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q106 (@And.right _ _ (@Air.Q_inc V S K _ P a k _ qi5 _ q7 (@stock_nn S K _ I _ G μ) (@stock_nn S K _ _ _ M ν)))
     have q108 := Cash.Proof.hadd _ _ _ _ _ q93 q107 (@Cash.Proof.both ℝ _ _ _ q104 _ _ _ _ (@Cash.Proof.left1 ℝ _ q85 q25 q104 _ _ (@Cash.Proof.aj ℝ _ q25 q104) (@Cash.Proof.aj ℝ _ q85 _)) (@Cash.Proof.both ℝ _ q87 q81 q99 q102 _ _ _ q97
       (@Cash.Proof.aj ℝ _ q81 q102) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have q109 := @Cash.Proof.left1 ℝ _ q42 q59 q81 Cash.Proof.z q42 q80 (@Cash.Proof.azr ℝ q3 q42)
     have q110 := @Cash.Proof.cLeaf ℝ q3 q54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q111 := @Cash.Proof.both ℝ _ q41 q62 q21 q101 Cash.Proof.z Cash.Proof.z Cash.Proof.z q98 q110 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q112 := @Cash.Proof.both ℝ _ q70 q68 q81 q102 q42 Cash.Proof.z q42 q109 q111 (@Cash.Proof.azr ℝ q3 q42)
     have q113 := @Cash.Proof.cLeaf ℝ q3 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q114 := @Cash.Proof.right0 ℝ _ q25 q104 q38 Cash.Proof.z q104 q113 (@Cash.Proof.azl ℝ q3 q104)
     have q115 := @Cash.Proof.both ℝ _ q37 q38 q85 (Cash.Proof.node q25 q104) Cash.Proof.z q104 q104 q78 q114 (@Cash.Proof.azl ℝ q3 q104)
     have q116 := Cash.Proof.both _ _ _ _ _ _ _ q115 q112 (@Cash.Proof.aj ℝ q3 q104 q42)
     have q119 := fun (q1 : ¬solo G a k u ≤ q2) => have q48 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q35 q33 q47) (Cash.Proof.negLE _ _ _ q1) :); have q73 := (Cash.Proof.hadd _ _ _ _ _ q48 q66
       (Cash.Proof.left1 _ _ _ _ _ q71 q72) :); have q117 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q73 q108 q116 :); have q118 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q17 q117
       (@Cash.Proof.both ℝ _ _ q23 q104 q42 _ _ _ (@Cash.Proof.cLeaf ℝ _ q12 _ _ (@Eq.refl Bool true)) q29 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q118 :)
     exact Classical.byContradiction q119)

  suffices ∃ j, ν (.inl j) ≠ 0 by
    obtain ⟨j,hj⟩ := this
    have hh : H'.play (a.ticket p) ≤ M.reward (a.ticket p) (.inl j) :=
      ciSup_le (fun i => ν.maximal hν hj (.inr i))
    dsimp only [M,either,reward,Sum.elim_inl] at hh
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ qi2 _ _ _ _ _ _ _ _
     let q2 := Air.ticket a p
     let q3 := play H q2
     let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q5 := @Cash.Proof.normAtom ℝ q4 (DFunLike.coe q2 (H.lot j))
     have q6 := Cash.Proof.normAdd _ _ _ _ _ q5 (@Cash.Proof.normAtom ℝ q4 (H.score j)) (@Cash.Proof.aj ℝ _ _ _)
     let q7 := Cash.Proof.pre (H.score j) 1 Cash.Proof.eps
     have q8 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q9 := Cash.Proof.pre (DFunLike.coe q2 (H.lot j)) 1 Cash.Proof.eps
     have q10 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q11 := Cash.Proof.both _ _ _ _ _ _ _ q10 q8 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)
     have q13 := @Cash.Proof.aj ℝ q4 q12 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7))
     have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) (Cash.Proof.normNeg _ _ _ q6 q11) q13
     have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 (@le_play S K qi1 J qi2 H q2 j)
     let q16 := Cash.Proof.pre (play H' q2) 1 Cash.Proof.eps
     have q17 := @Cash.Proof.cLeaf ℝ q4 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (play H' q2)) q17
     have q19 := @Cash.Proof.ajs ℝ q4 q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
     have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q18 q19
     have q21 := @Cash.Proof.cLeaf ℝ q4 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q22 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q23 := Cash.Proof.both _ _ _ _ _ _ _ q21 q22 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b) (Cash.Proof.normNeg _ _ _ q20 q23) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q26 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 b) q26
     have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (H.score j)) q27 (@Cash.Proof.ajs ℝ _ _ _)
     let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
     have q30 := @Cash.Proof.aj ℝ q4 q29 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
     have q31 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.node q29 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7))
     have q32 := Cash.Proof.normAdd _ _ _ _ _ q5 q28 (Cash.Proof.right1 _ _ _ _ _ q30 q31)
     have q33 := Cash.Proof.normSub _ _ _ _ _ q32 q18 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q34 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q33 hh
     have q37 := fun (q1 : ¬b ≤ q3 - play H' q2) => have q25 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q24 (@Cash.Proof.negLE ℝ _ b _ q1) :); have q35 := (Cash.Proof.hadd _ _ _ _ _ q25 q34 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
       (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q26 q17 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _)) :); have q36 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q15 q35
       (@Cash.Proof.both ℝ _ q12 _ _ _ _ _ _ q22 (@Cash.Proof.both ℝ _ _ _ q29 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q9 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q7 _ _ rfl) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :);
       (Cash.Proof.hfalse q36 :)
     exact Classical.byContradiction q37)

  by_contra! hz
  let r := Sum.elim (fun _ : J => Classical.ofNonempty) (id : J' → J')
  have er : G.winnings H' a k μ (ν.map r) = G.winnings M a k μ ν := by
    have e1 : H'.stock (ν.map r) = M.stock ν := by
      unfold stock; rw [Toss.map_avg]
      exact ν.avg_congr (by rintro (i|i) hi; exact (hi (hz i)).elim; rfl)
    rw [winnings,winnings,e1,Toss.map_avg]
    congr 2
    exact ν.avg_congr (by rintro (i|i) hi; exact (hi (hz i)).elim; rfl)

  obtain ⟨u,v,eq⟩ := G.pot_attained H a k
  have el : G.winnings M a k u (v.map Sum.inl) = G.winnings H a k u v - b := by
    simp only [winnings,stock,Toss.map_avg,M,either,Sum.elim_inl,Toss.sub,Toss.const]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 _ _ _ _ _ _ _ _
     let q2 := Air.Q a k (Toss.avg u G.lot + Toss.avg v fun i => H.lot i)
     let q3 := Toss.avg u G.score
     let q4 := Toss.avg v H.score
     let q5 := q2 + (q3 + (q4 - b))
     let q6 := Air.Q a k (Toss.avg u G.lot + Toss.avg v H.lot) + (q3 + q4) - b
     let q8 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q9 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 b) q9
     have q11 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q3) (@Cash.Proof.normAtom ℝ q8 q4) (@Cash.Proof.ajs ℝ _ _ _)
     let q12 := Cash.Proof.pre q2 1 Cash.Proof.eps
     let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
     let q14 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
     have q15 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) q11 (@Cash.Proof.ajs ℝ q8 q13 q14)
     have q16 := @Cash.Proof.aj ℝ q8 q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
     have q17 := @Cash.Proof.aj ℝ q8 q14 (Cash.Proof.node q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)))
     have q18 := Cash.Proof.normSub _ _ _ _ _ q15 q10 (Cash.Proof.left1 _ _ _ _ _ q16 q17)
     have q19 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) (@Cash.Proof.normAdd ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q3) (@Cash.Proof.normSub ℝ _ q4 b _ _ _ (@Cash.Proof.normAtom ℝ q8 q4) q10 (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.right0 ℝ _ _ _ _ q14 _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ q14 _))) (@Cash.Proof.right1 ℝ _ q14 _ q13 _ _ q16 q17)
     have q20 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q21 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q22 := Cash.Proof.both _ _ _ _ _ _ _ q20 q21 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q23 := @Cash.Proof.cLeaf ℝ q8 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q24 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q25 := @Cash.Proof.both ℝ _ q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) (Cash.Proof.leaf ⟨1, 0, 0⟩
       (Cash.Proof.pre b 1 Cash.Proof.eps)) Cash.Proof.z Cash.Proof.z Cash.Proof.z q23 q24 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q26 := Cash.Proof.both _ _ _ _ _ _ _ q22 q25 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
     have q27 := Cash.Proof.normSub _ _ _ _ _ q18 (Cash.Proof.normNeg _ _ _ q19 q26) q26
     have q28 := fun (q7 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q6) => Cash.Proof.certify _ _ _ _ q27 q7
     have q31 := fun (q29 : Cash.Proof.cmp Cash.Proof.Kind.gt q6 q5) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q5 q6 _ _ _ q19 (@Cash.Proof.normNeg ℝ _ q6 _ _ q18 q26) q26) q29
     have q33 := @Cash.Proof.mzl ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q34 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q8) q33
     have q36 := fun (q32 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q35 := (Cash.Proof.hadd _ _ _ _ _ q32 q34 (@Cash.Proof.azl ℝ q8 Cash.Proof.z) :); (Cash.Proof.hfalse q35 :)
     have q39 := fun (q1 : ¬q5 = q6) => have q37 := (Or.resolve_left (Or.imp q28 q31 (Cash.Proof.neCases _ _ _ q1)) q36 :); have q38 := (Cash.Proof.hadd _ _ _ _ _ q37 (@Cash.Proof.hz ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z) :);
       (Cash.Proof.hfalse q38 :)
     exact Classical.byContradiction q39)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 _ qi5 qi6 qi7 qi8 qi9 qi10
   let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q3 := Cash.Proof.pre (pot G H a k) 1 Cash.Proof.eps
   have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (pot G H a k)) q4
   let q6 := Cash.Proof.pre (winnings G H a k u v) 1 Cash.Proof.eps
   have q7 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
   have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (winnings G H a k u v)) q5 q7
   have q9 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.eq _ _ _ q8 eq
   have q10 := @Cash.Proof.normAtom ℝ q2 (winnings G M a k u (Toss.map v Sum.inl))
   let q11 := Cash.Proof.pre (winnings G M a k u (Toss.map v Sum.inl)) 1 Cash.Proof.eps
   have q12 := @Cash.Proof.cLeaf ℝ q2 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q13 := Cash.Proof.pre (winnings G M a k μ ν) 1 Cash.Proof.eps
   have q14 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
   have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (winnings G M a k μ ν)) (Cash.Proof.normNeg _ _ _ q10 q12) q14
   have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 (hm u (Toss.map v Sum.inl))
   let q17 := Cash.Proof.pre b 1 Cash.Proof.eps
   have q18 := @Cash.Proof.cLeaf ℝ q2 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q18
   let q20 := Cash.Proof.pre (pot G H' a k) 1 Cash.Proof.eps
   have q21 := @Cash.Proof.cLeaf ℝ q2 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (pot G H' a k)) q21
   let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ q3
   let q24 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
   have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (pot G H a k)) q22 (@Cash.Proof.ajs ℝ q2 q23 q24)
   have q26 := @Cash.Proof.ajs ℝ q2 q24 (Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
   have q27 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q17) q24) q23
   have q28 := Cash.Proof.normSub _ _ _ _ _ q25 q19 (Cash.Proof.left0 _ _ _ _ _ q26 q27)
   have q29 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q28 hb
   have q30 := Cash.Proof.hadd _ _ _ _ _ q16 q29 (@Cash.Proof.both ℝ _ _ _ _ q23 _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ q23) (@Cash.Proof.aj ℝ _ _ _))
   have q31 := @le_pot _ _ K qi1 P _ _ _ _ G H' qi4 qi10 _ qi6 _ qi8 a k μ (Toss.map ν r)
   have q32 := @Cash.Proof.normAtom ℝ q2 (winnings G H' a k μ (Toss.map ν r))
   let q33 := Cash.Proof.pre (winnings G H' a k μ (Toss.map ν r)) 1 Cash.Proof.eps
   have q34 := @Cash.Proof.cLeaf ℝ q2 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q35 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q20) (Cash.Proof.leaf ⟨0, 1, 0⟩ q33)
   have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (pot G H' a k)) (Cash.Proof.normNeg _ _ _ q32 q34) q35
   have q37 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q36 q31
   have q38 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (winnings G M a k μ ν)) (Cash.Proof.normNeg _ _ _ q32 q34) (@Cash.Proof.ajs ℝ _ _ _)) er
   have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q33) (@Eq.refl Bool true)
   have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q13) rfl
   have q41 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q33) (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
   have q42 := Cash.Proof.heqMul _ _ _ q38 (Cash.Proof.mulL _ _ _ _ _ _ q39 q40 q41)
   have q43 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ b _ _ _ (@Cash.Proof.normAtom ℝ q2 (winnings G H a k u v)) q19 (@Cash.Proof.ajs ℝ _ _ _))
     (Cash.Proof.normNeg _ _ _ q10 q12) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))) el
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q6) rfl
   have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q11) (@Eq.refl Bool true)
   have q46 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q17) rfl
   let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
   have q48 := @Cash.Proof.aj ℝ q2 q47 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17)
   let q49 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
   have q50 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q47 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17)) q49
   have q51 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q45 q46 q48) q44 q50
   have q52 := Cash.Proof.hadd _ _ _ _ _ q42 (Cash.Proof.heqMul _ _ _ q43 q51) (@Cash.Proof.right1 ℝ _ _ q49 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q49 _ _ (@Cash.Proof.aj ℝ _ _ q49) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q53 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q37 q52 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q47 _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ q47 _)) (@Cash.Proof.right0 ℝ _ _ _ _ _ _
     (@Cash.Proof.cLeaf ℝ _ q33 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q54 := @Cash.Proof.cLeaf ℝ q2 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q55 := @Cash.Proof.cLeaf ℝ q2 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q56 := @Cash.Proof.cLeaf ℝ q2 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q57 := Cash.Proof.both _ _ _ _ _ _ _ q55 q56 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q58 := Cash.Proof.both _ _ _ _ _ _ _ q54 q57 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q59 := @Cash.Proof.cLeaf ℝ q2 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q60 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q13) q49 (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) Cash.Proof.z q49 q59 (@Cash.Proof.azl ℝ q2 q49)
   have q61 := Cash.Proof.left1 _ _ _ _ _ q60 (@Cash.Proof.aj ℝ q2 q23 q49)
   have q62 := Cash.Proof.both _ _ _ _ _ _ _ q58 q61 (@Cash.Proof.azl ℝ q2 (Cash.Proof.node q23 q49))
   have q63 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q30 q53 q62
   have q64 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 q63 (@Cash.Proof.both ℝ _ _ _ q23 q49 _ _ _ (@Cash.Proof.cLeaf ℝ _ q3 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q6 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ q2 Cash.Proof.z))
   exact Classical.byContradiction (fun (q1 : ¬False) => Cash.Proof.hfalse q64))

lemma pot_product [NumberField K] (k : Temp P) (hk : 0 < k.val)
    (s : Finset (FinPlace K)) :
    ∑ _ ∈ spots s, G.pot H (cold K) P.frozen ≤
      ∑ w ∈ spots s, G.pot H (warm w) k := by
  obtain ⟨μ,ν,h⟩ := G.pot_attained H (cold K) P.frozen
  rw [h]
  apply le_trans _ (Finset.sum_le_sum (fun _ _ => G.le_pot H _ k μ ν))
  unfold winnings
  simp only [Finset.sum_add_distrib]
  apply add_le_add _ (le_refl _)
  exact Air.Q_product k hk s (add_nonneg (G.stock_nn _) (H.stock_nn _))

end Game
end OAI.NumberTheory.RankCircuits.PF
