-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.ShaFiniteness.Flags.Pod.Panels

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Pod
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq XTR
open OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096


variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
  {c : Book V}
variable {L : Type*} [RankLat L] {ρ : GateAction L} {S : CompleteSublattice L}
  (P : Panels c ρ S)

namespace Panels

def Quote (_ : Panels c ρ S) (f : Path → G.R) (r : ℝ) : Prop :=
  Legal f ∧ ∃ x, HasSt (ravg f / V.dim) x ∧ r = total L * x

variable {P} {f g : Path → G.R} {r s : ℝ}

lemma Quote.add (h : P.Quote f r) (k : P.Quote g s) :
    P.Quote (fun i => f i + g i) (r+s) := by
  obtain ⟨lf,x,h,rfl⟩ := h
  obtain ⟨lg,y,k,rfl⟩ := k
  refine ⟨by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_add J) (Plot.app (lf J) ‹Plot x›)) (Plot.app (lg J) ‹Plot x›),x+y,?_,(mul_add ..).symm⟩
  rw [ravg_add lf lg,add_div]; exact h.add k

lemma Quote.sub (h : P.Quote f r) (k : P.Quote g s) :
    P.Quote (fun i => f i - g i) (r-s) := by
  obtain ⟨lf,x,h,rfl⟩ := h
  obtain ⟨lg,y,k,rfl⟩ := k
  refine ⟨by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (lf J) ‹Plot x›)) (Plot.app (lg J) ‹Plot x›),x-y,?_,(mul_sub ..).symm⟩
  rw [ravg_sub lf lg,sub_div]; exact h.sub k

lemma Quote.smul (t : ℝ) (h : P.Quote f r) :
    P.Quote (fun i => G.ofReal t * f i) (t*r) := by
  obtain ⟨lf,x,h,rfl⟩ := h
  refine ⟨by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_mul J) (legal_auto (Scale.ofReal G t) J)) (Plot.app (lf J) ‹Plot x›),t*x,?_,mul_left_comm ..⟩
  rw [ravg_mul _ lf,mul_div_assoc]; exact (HasSt.ofReal _ _).mul h

lemma Quote.le (h : P.Quote f r) (k : P.Quote g s) (b : ∀ i, f i ≤ g i) :
    r ≤ s := by
  obtain ⟨lf,x,h,rfl⟩ := h
  obtain ⟨lg,y,k,rfl⟩ := k
  refine mul_le_mul_of_nonneg_left ((h.le k).mpr ?_) (total_nonneg _)
  have := div_le_div_of_nonneg_right (ravg_mono lf lg b) P.dim_pos.le
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q3 := @instHFiniteArr _ _ instHFiniteKeys (@instHFiniteFixedOfFinite _ Bool.instFinite)
   have q4 := @instHFiniteProdObj _ _ q3 (@instHFiniteFixedOfFinite _ Bool.instFinite)
   have q5 := @instHFiniteArr _ _ (instHFiniteHFin lanes) q4
   have q6 := @lane_nonempty Keys lanes
   have q7 := @Scale.instIsStrictOrderedRingR G
   let q8 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q7 }
   let q9 := ravg f / HX.Obj.dim V - ravg g / HX.Obj.dim V
   let q10 := max q9 0
   let q11 := Tropic.Op.sub q8 q10 (Tropic.Step.zero q8)
   let q12 : (Tropic.Basis q8) := { base := 11, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Tropic.Op.sub q8 q10 q9) fun h => q9) (Tropic.fork q8 2 (fun h => q10) (Tropic.fork q8 3 (fun h => q11) fun h => Tropic.Step.zero q8)) }
   have q13 := Tropic.spot_intro q8 q12 0 (Tropic.Op.sub q8 q10 q9) 11 rfl rfl
   have q14 := Tropic.Lin.radd _ _ _ _ q13 _ _ (Tropic.spot_intro q8 q12 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q8 q12 2 q10 11 rfl rfl) (Tropic.Op.subRow q8 q10 q9)
   have q15 := Tropic.spot_intro q8 q12 4 (Tropic.Step.zero q8) 11 rfl rfl
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q12 3 q11 11 rfl rfl) _ _ q15 _ _ (Tropic.spot_intro q8 q12 2 q10 11 rfl rfl) (Tropic.Op.subRow q8 q10 (Tropic.Step.zero q8))
   have q17 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzNeg _ _ _ q16)
   have q18 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) (Tropic.Step.zero q8))
   have q19 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q17) (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q15 q18)
   have q20 := Tropic.Op.leSub q8 (ravg f / HX.Obj.dim V) (ravg g / HX.Obj.dim V)
   have q21 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q8 q12 1 q9 11 rfl rfl) (@Iff.mp _ (Tropic.Good q8 true true q9) q20 this)
   let q24 := Tropic.Step.two q8
   let q26 := Tropic.Step.one q8
   have q30 := fun (q28 : Tropic.Good q8 false false q26) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q28)
   have q32 := Tropic.Lin.ofGood _ _ false q10 false _ _ q15 rfl
   have q36 := Tropic.checked q8 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1))) 11 rfl rfl
   have q49 := fun (q1 : ¬AlmostLE 2 (ravg f / HX.Obj.dim V) (ravg g / HX.Obj.dim V)) => have q27 := (fun (q25 : ¬Tropic.Cmp q8 q24 q26 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :); have q31 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q27) q30 :); have q38 := (fun (q23 : ¬Tropic.Cmp q8 q24 q10 q11) => have q33 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q12 3 q11 11 rfl rfl) q23 :);
     have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) q32 (Tropic.Pack.spot (Nat.pow 11 3)) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q12 _ q10 _ (Tropic.Lin.rzNeg _ _ _ q16)) _ q34 :);
     (Tropic.Lin.finish q8 q12 false q10 false (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q8 q12 2 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
     (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) q35 0 q36 q31 :) :); have q41 := (fun
     (q22 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q10 q9)) => have q39 := (Tropic.Op.maxComp q8 q9 (Tropic.Step.zero q8) q22 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q31 q39 :) :);
     have q42 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q41) :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))
     (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q13 q42) :); have q47 := (fun (q44 : Tropic.Good q8 true true q11) => have q45 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.maxY q8 q9 (Tropic.Step.zero q8)) q44 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q38) q31 q45 :) :); (Tropic.Lin.finish q8 q12 true q11 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4)))
                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q43) 0
                                                       (@Tropic.checked q8 q12 _ 11 rfl rfl) q47 :)
   exact Classical.byContradiction q49)

lemma Quote.eq (h : P.Quote f r) (k : P.Quote g s) (b : ∀ i, f i = g i) :
    r = s :=
  (h.le k fun i => (b i).le).antisymm (k.le h fun i => (b i).ge)

variable (P)

lemma zero : P.Quote (fun _ => 0) 0 :=
  ⟨by exact fun I => plot_fun fun J r x a => legal_auto 0 J,0,by rw [ravg_const,zero_div]; exact .zero,by simp⟩

lemma mass : P.Quote (fun _ => V.dim) (total L) :=
  ⟨by exact fun I => plot_fun fun J r x a => legal_auto (HX.Obj.dim V) J,1,by rw [ravg_const,div_self P.dim_pos.ne']; exact .one,by simp⟩

lemma both (p q) :
    P.Quote (fun l => (rectangle c p l ⊓ rectangle c q l).dim)
      (len (P.panel p ⊓ P.panel q)) := by
  refine ⟨by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (HX.Obj.Sub.legal_dim J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (HX.Obj.Sub.legal_inf J) (legal_auto V J)) (Plot.app (legal_rectangle c p J) ‹Plot x›))
               (Plot.app (legal_rectangle c q J) ‹Plot x›)),_,?_,P.value _ _⟩
  rw [ravg_div _ (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (HX.Obj.Sub.legal_dim J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (HX.Obj.Sub.legal_inf J) (legal_auto V J)) (Plot.app (legal_rectangle c p J) ‹Plot x›))
    (Plot.app (legal_rectangle c q J) ‹Plot x›)))]
  have h := ravg_unit (by exact fun I => legal_intersection c p q I) (intersection_unit c P.dim_pos p q)
  exact has_sts (show ravg (intersection c p q) ≼ 1 from by (set_option backward.isDefEq.respectTransparency false in
                                                             have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                             have qq3 := @instHFiniteArr _ _ instHFiniteKeys (@instHFiniteFixedOfFinite _ Bool.instFinite)
                                                             have qq4 := @instHFiniteProdObj _ _ qq3 (@instHFiniteFixedOfFinite _ Bool.instFinite)
                                                             have qq5 := @instHFiniteArr _ _ (instHFiniteHFin lanes) qq4
                                                             have qq6 := @lane_nonempty Keys lanes
                                                             let qq7 := ravg (intersection c p q)
                                                             have qq8 := @Scale.instIsStrictOrderedRingR G
                                                             let qq9 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := qq8 }
                                                             have qq10 := Tropic.spot_intro qq9 ({ base := 7, env := Tropic.fork qq9 0 (fun h => Tropic.Op.sub qq9 qq7 (Tropic.Step.one qq9)) (Tropic.fork qq9 1 (fun h => Tropic.Step.one qq9)
                                                               fun h => qq7) }) 1 (Tropic.Step.one qq9) 7 rfl rfl
                                                             have qq11 := Tropic.spot_intro qq9 ({ base := 7, env := Tropic.fork qq9 0 (fun h => Tropic.Op.sub qq9 qq7 (Tropic.Step.one qq9)) (Tropic.fork qq9 1 (fun h => Tropic.Step.one qq9)
                                                               fun h => qq7) }) 0 (Tropic.Op.sub qq9 qq7 (Tropic.Step.one qq9)) 7 rfl rfl
                                                             have qq12 := @Iff.mp (qq7 ≤ 1) (Tropic.Good qq9 true true (Tropic.Op.sub qq9 qq7 (Tropic.Step.one qq9))) (Tropic.Op.leSub qq9 qq7 (Tropic.Step.one qq9)) (And.right h)
                                                             have qq14 := Tropic.Lin.ofGood qq9 ({ base := 7, env := Tropic.fork qq9 0 (fun h => Tropic.Op.sub qq9 qq7 (Tropic.Step.one qq9)) (Tropic.fork qq9 1 (fun h => Tropic.Step.one qq9)
                                                               fun h => qq7) }) true qq7 true (Tropic.Op.sub qq9 qq7 (Tropic.Step.one qq9)) (Tropic.Pack.spot (Nat.pow 7 0)) qq11 qq12
                                                             have qq16 := Tropic.Lin.ofZero _ _ true qq7 _ (@Tropic.Lin.radd qq9 _ _ _ qq11 _ _ qq10 qq7 _ (@Tropic.spot_intro qq9 _ 2 qq7 7 rfl rfl) (@Tropic.Op.subRow qq9 qq7 _))
                                                             have qq20 := Tropic.spot_intro qq9 ({ base := 7, env := Tropic.fork qq9 0 (fun h => Tropic.Op.sub qq9 qq7 (Tropic.Step.one qq9)) (Tropic.fork qq9 1 (fun h => Tropic.Step.one qq9)
                                                               fun h => qq7) }) 2 qq7 7 rfl rfl
                                                             have qq21 := Tropic.checked qq9 ({ base := 7, env := Tropic.fork qq9 0 (fun h => Tropic.Op.sub qq9 qq7 (Tropic.Step.one qq9)) (Tropic.fork qq9 1 (fun h => Tropic.Step.one qq9)
                                                               fun h => qq7) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Pack.swap
                                                               (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) 1))) 7 rfl rfl
                                                             have qq23 := fun (qq1 : ¬Grow 2 qq7 1) => have qq13 := (Tropic.Lin.ofSmall qq9
                                                               ({ base := 7, env := Tropic.fork qq9 0 (fun h => Tropic.Op.sub qq9 qq7 (Tropic.Step.one qq9)) (Tropic.fork qq9 1 (fun h => Tropic.Step.one qq9) fun h => qq7) }) true qq7 true
                                                               (Tropic.Step.one qq9) (Tropic.Pack.spot (Nat.pow 7 1)) qq10 qq1 :); have qq15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) qq13
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) qq14 :); have qq19 := (fun (qq17 : Tropic.Good qq9 true true qq7) => Tropic.Step.cmp_z qq9 (Tropic.Step.two qq9) qq7
                                                               (Tropic.Step.one qq9) qq1 (Tropic.Step.sign_zero qq9 qq7 (And.left h) qq17) :);
                                                               (Tropic.Lin.finish qq9 ({ base := 7, env := Tropic.fork qq9 0 (fun h => Tropic.Op.sub qq9 qq7 (Tropic.Step.one qq9)) (Tropic.fork qq9 1 (fun h => Tropic.Step.one qq9) fun h =>
                                                                  qq7) }) true qq7 true (Tropic.Pack.spot (Nat.pow 7 2)) qq20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot
                                                                  (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 7 0))))) (Tropic.Lin.plus _ _ _ _ _ qq16 _ qq15) 0 qq21 qq19 :)
                                                             exact Classical.byContradiction qq23))

lemma one (p) : P.Quote (fun l => (rectangle c p l).dim) (len (P.panel p)) := by
  simpa using P.both p p

end Panels

def rawGap (A B : V.Sub) : G.R := A.dim - (A ⊓ B).dim

namespace Panels

lemma cost (p q) :
    P.Quote (fun l => rawGap (rectangle c p l) (rectangle c q l))
      (gap (P.panel p) (P.panel q)) := by
  rw [gap_eq]; exact (P.one p).sub (P.both p q)

lemma mono {p q} (h : ∀ l, rectangle c p l ≤ rectangle c q l) :
    P.panel p ≤ P.panel q :=
  gap_eq_zero.mp ((P.cost p q).eq P.zero fun l => by simp [rawGap,inf_eq_left.mpr (h _)])

lemma antitone (g : Gate) (a : Vec) : Antitone (fun x => P.panel (g,a,x)) :=
  fun _ _ h => P.mono fun _ => HX.Obj.Flag.antitone _ (std_strictMono.monotone h)

lemma panel_zero (g) (x : ℝ) : P.panel (g,0,x) = if x ≤ 0 then ⊤ else ⊥ := by
  have e : std x ≤ 0 ↔ x ≤ 0 := std_strictMono.le_iff_le
  split
  · next h => exact len_eq_total.mp ((P.one _).eq P.mass fun l => by
      simp [rectangle,vector_zero,c.zero,HX.Obj.Flag.cut_zero,e,h])
  · next h => exact len_eq_zero.mp ((P.one _).eq P.zero fun l => by
      simp [rectangle,vector_zero,c.zero,HX.Obj.Flag.cut_zero,e,h])

end Panels
end OAI.NumberTheory.ShaFiniteness.Pod
