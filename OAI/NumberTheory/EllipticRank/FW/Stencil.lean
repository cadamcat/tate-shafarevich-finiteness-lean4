-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.FW.Ink

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FW
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj Geo Hue
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

/-- Standard finite peel by leak against test subspaces. -/
theorem finite_peel {ι : Type*} [Fintype ι] (D : V.Sub)
    (X Y : ι → V.Sub) (r e : G.R) (he : 0 ≤ e)
    (inD : ∀ i, X i ≤ D)
    (diag : ∀ i, r ≤ (X i).leak (Y i))
    (off : ∀ i j, i ≠ j → (X j).leak (Y i) ≤ e) :
    Fintype.card ι * (r - Fintype.card ι * e) ≤ D.dim := by
  classical
  have tiny (i) (s : Finset ι) (hi : i ∉ s) :
      (s.sup X).leak (Y i) ≤ s.card * e := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sup_insert,Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,
        add_mul, one_mul, Sub.sup_leak, add_comm]
      exact add_le_add (ih (by grind))
        ((Sub.leak_anti_right _ le_sup_right).trans (off i j (by grind)))
  have big (s : Finset ι) : s.card * (r - Fintype.card ι * e) ≤ (s.sup X).dim := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sup_insert,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
        add_mul, one_mul]
      have k : (s.card:G.R) ≤ Fintype.card ι := by exact_mod_cast Finset.card_le_univ s
      have t := Sub.leak_triangle (X i) (s.sup X) (Y i)
      rw [Sub.leak_eq (X i) (s.sup X)] at t

      linarith only [t,diag i,ih,tiny i s hi,mul_le_mul_of_nonneg_right k he]
  exact (big Finset.univ).trans (Sub.dim_mono (Finset.sup_le (by exact fun i _ => inD i)))

namespace Pattern

/-- 49 slots through which to factor the (`cross` − 1) kernel.
Decode-after-encode on diagonal is 2; off-diagonal it vanishes
except for orthogonal pairs. -/
inductive Slot where
  | row (i : Fin 16)
  | col (i : Fin 16)
  | size (i : Fin 16)
  | base
deriving Fintype, DecidableEq

abbrev Book (V : C.Obj) := Πₕ _ : fixed Slot, V

open Slot

def slot (V : C.Obj) (i : Slot) : V ⟶ₕ Book V := Hom.single (fun _ => V) (std i)
def look (V : C.Obj) (i : Slot) : Book V ⟶ₕ V := Hom.eval (fun _ => V) (std i)

def encode (V : C.Obj) (x : Glyph) : V ⟶ₕ Book V :=
  slot V (row x.1) + slot V (col x.2.1) + slot V (size x.2.2) + slot V base

def decode (V : C.Obj) (x : Glyph) : Book V ⟶ₕ V :=
  look V (row x.1) + look V (col x.2.1) + look V (size x.2.2) - look V base

def pages (X : V.Sub) : (Book V).Sub := Sub.pi (fun _ => X)

theorem pages_dim (X : V.Sub) : (pages X).dim = 49 * X.dim := by
  have h : (hcard (fixed Slot):ℝˢ) = 49 := by
    (suffices q0 : Eq (α := ℝ) (Nat.cast (Nat.card Slot)) (Nat.cast (nat_lit 49)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q1 := fixed Slot
        have q2 := @Transfer.Prog.models_empty ShelfModel.Stage.first
        have q3 := @Transfer.tr_std ShelfModel.Stage.first Type Slot
        have q4 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q1 _ (fun i => Slot) q2 q3
        have q5 := Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q1) _ q4
        have q6 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard q1) _ (fun i => Nat.card Slot) q2 q5
        have q7 := Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard q1)) _ q6
        have q8 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Nat.cast 49)
        have q9 := Transfer.tr_eq _ _ (hnatCast (hcard q1)) _ _ _ q7 q8
        exact Transfer.finish _ _ q9 (fun (q10 : ShelfModel.Sample) => q0)))
    have : Fintype.card Slot = 49 := by decide
    simp [this]
  rw [pages,Sub.dim_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto V J) (hU := by exact fun I => plot_fun fun J r x a => legal_auto X J) (fun _ => X),Scale.sum_const,h]
  simp

theorem fits (X : V.Sub) (x : Glyph) : (encode V x).image X ≤ pages X := by
  rw [Hom.image_le_iff]
  intro z hz
  rw [encode,Hom.add_apply,Hom.add_apply,Hom.add_apply]
  have h (i) : slot V i z ∈ₕ pages X := by
    rw [pages,slot,Hom.single_mem_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto V J) (hU := by exact fun I => plot_fun fun J r x a => legal_auto X J)]
    exact hz
  exact Sub.add_mem _ (Sub.add_mem _ (Sub.add_mem _ (h _) (h _)) (h _)) (h _)

theorem select (i j) (z : V.El ⊤) : look V i (slot V j z) = if i = j then z else 0 := by
  rw [look,slot,Hom.eval_apply]
  split
  · next e => rw [e,Hom.eval_single_self (hA := by exact fun I => plot_fun fun J r x a => legal_auto V J)]
  · next e => rw [Hom.eval_single_of_ne (hA := by exact fun I => plot_fun fun J r x a => legal_auto V J) (mt std_inj.mp e)]

theorem read (x y) (z : V.El ⊤) :
    decode V x (encode V y z) = x.cross y • z - z := by
  simp [decode,encode,select,Glyph.cross,add_nsmul]
  split_ifs <;> simp

theorem closed (X : V.Sub) (x y) :
    (decode V x).image ((encode V y).image X) ≤ X := by
  rw [← Hom.image_comp, Hom.image_le_iff]
  intro z hz
  rw [Hom.comp_apply,read]
  refine X.sub_mem ?_ hz
  generalize x.cross y = n
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul]; exact X.add_mem ih hz

theorem diagonal (inj : (Hom.id V + Hom.id V).ker = ⊥) (X : V.Sub) (x) :
    (decode V x).image ((encode V x).image X) = X := by
  refine Sub.eq_of_le_of_dim_ge (closed ..) ?_
  have e : (decode V x).comp (encode V x) = Hom.id V + Hom.id V := by
    ext z
    rw [Hom.comp_apply,read,Glyph.cross_self,Hom.add_apply,Hom.id_apply]
    abel
  rw [← Hom.image_comp,e,(Hom.ker_eq_bot_iff.mp inj).dim_image]

theorem away (X : V.Sub) {x y} (ne : x ≠ y) (no : ¬Glyph.Orthogonal x y) :
    (decode V x).image ((encode V y).image X) ≤ ⊥ := by
  have t : x.cross y = 1 := by
    unfold Glyph.Orthogonal at no; have := Glyph.cross_away ne; omega
  rw [← Hom.image_comp,Hom.image_le_iff]
  intro z _
  simp [read,t]

end Pattern

open Pattern

set_option maxHeartbeats 4000000 in
/-- Cube data cannot exist: code all points in 49 copies of the sheet,
then decode each modulo its red. By the leak properties we pack
4096 × (~1) into 49 × (~48). -/
theorem Cube.absurd {p : (NSA.fixed Stage)} (a : Cube p V) : False := by
  have ee : 0 ≤ 11 * a.δ := by linarith only [a.δ_pos]
  have peel := finite_peel (pages a.sheet)
    (fun x => (encode V x).image (a.point x))
    (fun x => (decode V x).preimage (a.ink R x))
    (a.signal - 20 * a.δ) _ ee
    (fun x => (Hom.image_mono _ (a.point_in x)).trans (fits _ _))
    (fun x => by
      rw [← Hom.leak_image,Pattern.diagonal a.sep]
      exact a.diagonal x)
    (fun x y ne => by
      rw [← Hom.leak_image]
      by_cases h : x.Orthogonal y
      · exact (Sub.leak_mono_left (Pattern.closed ..) _).trans (a.off h)
      · rw [Sub.leak_eq_zero.mpr ((Pattern.away _ ne h).trans bot_le)]
        exact ee)
  rw [pages_dim,show (Fintype.card Glyph : G.R) = 4096 by norm_num [Glyph]] at peel
  have tiny : a.δ < a.signal / 1000000 := by
    unfold Cube.δ; (set_option backward.isDefEq.respectTransparency false in
                    let q2 := a.signal
                    let q3 := q2 / N a
                    have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                    let q5 := q2 / 1000000
                    have q7 := @Scale.instIsStrictOrderedRingR G
                    let q8 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q7 }
                    let q9 := Tropic.Step.one q8
                    have q11 := fun (q6 : Tropic.Good q8 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q6)
                    have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q13 := Tropic.Step.two q8
                    have q14 := @Iff.mp _ (¬Tropic.Cmp q8 q13 (N a) q9) (Iff.refl (¬Growth.Grow 2 (N a) 1)) (And.left (@size G kx C V p a))
                    let q15 := Tropic.Op.inv q8 (N a)
                    let q16 := Tropic.Op.sub q8 q5 q3
                    let q17 : (Tropic.Basis q8) := { base := 6000003, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => N a) fun h => q15)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q2) fun h => q3)
                      (Tropic.fork q8 5 (fun h => q5) fun h => q16)) }
                    have q18 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q8 q17 1 (N a) 6000003 rfl rfl) _ _ (Tropic.spot_intro q8 q17 2 q15 6000003 rfl rfl) (@Eq.refl (Scale.R G) q15) (Tropic.Step.cmp_z _ _ _ _ q14)
                    have q19 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q18)
                    have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 0 q9 6000003 rfl rfl))) _ q19
                    have q23 := fun (q21 : Tropic.Good q8 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q8 true true q2) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q2) (@signal_pos G kx C p V a) (Tropic.Step.of_zero q8 q2 true q21)
                    have q26 := fun (q24 : Tropic.Good q8 false false q15) => Tropic.Step.cmp_z _ _ _ _ q14 (@Iff.mp _ _ (@Tropic.Step.inv_good q8 _ q15 (@Eq.refl (Scale.R G) q15) _ _) q24)
                    have q27 := Tropic.Step.prod_nz q8 q2 q15 q3 (Tropic.Op.divRow q8 q2 (N a)) q23 q26
                    have q28 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q17 3 q2 6000003 rfl rfl) _ _ (Tropic.spot_intro q8 q17 2 q15 6000003 rfl rfl) _ _ (Tropic.spot_intro q8 q17 4 q3 6000003 rfl rfl) (Tropic.Op.divRow q8 q2
                      (N a)) q27
                    have q30 := Tropic.Op.flipMul q8 q2 (Tropic.Op.inv q8 1000000) q5 (Tropic.Op.divRow q8 q2 1000000)
                    have q31 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 1000000)
                    have q32 := Tropic.Lin.rscale q8 q17 q5 (Tropic.Pack.spot (Nat.pow 6000003 5)) (Tropic.spot_intro q8 q17 5 q5 6000003 rfl rfl) q2 (Tropic.Pack.spot (Nat.pow 6000003 3))
                      (Tropic.spot_intro q8 q17 3 q2 6000003 rfl rfl) 1000000 1 (Tropic.Op.scaleMul _ _ _ _ _ _ q30 q31)
                    have q33 := Tropic.Lin.rzPlus _ _ _ q32 _ (@Tropic.Lin.rzTimes q8 q17 _ (@Tropic.Lin.radd q8 q17 q16 _ (@Tropic.spot_intro q8 q17 6 q16 6000003 rfl rfl) q3 _ (Tropic.spot_intro q8 q17 4 q3 6000003 rfl rfl) q5 _
                      (Tropic.spot_intro q8 q17 5 q5 6000003 rfl rfl) (@Tropic.Op.subRow q8 q5 q3)) 1000000)
                    have q48 := Tropic.checked q8 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6000003 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000003 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 6000003 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6000003 1)) (Tropic.Pack.spot (Nat.pow 6000003 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 6000003 3)) (Tropic.Pack.spot (Nat.pow 6000003 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000003 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6000003 4)) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 6000003 3))))))) 6000003 rfl rfl
                    have q50 := fun (q1 : ¬q3 < q5) => have q38 := (fun (q36 : ¬Tropic.Op.le q8 q5 q3) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q8 q3 q5) q36) :); have q39 := (@Iff.mp _ (Tropic.Good q8 true true q16) (Tropic.Op.leSub q8 q5 q3)
                      (Classical.byContradiction q38) :); have q40 := (Tropic.Lin.ofGood q8 q17 true q2 true q16 (Tropic.Pack.spot (Nat.pow 6000003 6)) (Tropic.spot_intro q8 q17 6 q16 6000003 rfl rfl) q39 :);
                      have q41 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000003 6))) q40 1000000 :); have q45 := (fun (q29 : ¬Tropic.Cmp q8 q13 q2 q3) =>
                      have q34 := (Tropic.Lin.ofSmall q8 q17 true q2 true q3 (Tropic.Pack.spot (Nat.pow 6000003 4)) (Tropic.spot_intro q8 q17 4 q3 6000003 rfl rfl) q29 :); have q35 := (Tropic.Lin.times q8 q17 true q2 (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 6000003 4))) q34 1000000 :); have q42 := (Tropic.Lin.plus q8 q17 true q2 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000003 4))) 1000000) q35 (Tropic.Pack.times
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000003 6))) 1000000) q41 :); have q43 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q33) _ q42 :); (Tropic.Lin.finish q8 q17 true q2 true (Tropic.Pack.spot
                      (Nat.pow 6000003 3)) (Tropic.spot_intro q8 q17 3 q2 6000003 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6000003 5)) 1000000) (Tropic.Pack.swap
                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6000003 3)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6000003 6)) (Tropic.Pack.spot (Nat.pow 6000003 4))) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 6000003 5)))) 1000000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000003 4))) 1000000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 6000003 6))) 1000000))) q43 0 (@Tropic.checked q8 q17 _ 6000003 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q2) (@signal_pos G kx C p V a)) :) :);
                      have q46 := (Tropic.Mag.weak q8 q17 q13 q13 q2 (Tropic.Pack.spot (Nat.pow 6000003 3)) (Tropic.spot_intro q8 q17 3 q2 6000003 rfl rfl) q3 (Tropic.Pack.spot (Nat.pow 6000003 4))
                      (Tropic.spot_intro q8 q17 4 q3 6000003 rfl rfl) (Classical.byContradiction q45) q23 (Tropic.Mag.rootMark q8 q13) :); have q47 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q28) _ q46 :);
                      have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q17 0 q9 6000003 rfl rfl) _ _ (Tropic.spot_intro q8 q17 1 (N a) 6000003 rfl rfl) q14 q11 _ (Tropic.Mag.plus _ _ _ _ q20 _ q47) q48 :);
                      (Tropic.Mag.finish _ _ q49 :)
                    exact Classical.byContradiction q50)
  linarith only [peel,tiny,a.sheet_bound,a.signal_pos]

end OAI.NumberTheory.EllipticRank.FW
