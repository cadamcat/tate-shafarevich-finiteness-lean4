-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Orders

/-!
# The two quotes

Adding the two market quotes cancels the diagonal premium.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
open Stamp
open scoped Classical

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice (Price)

namespace Data

variable {c : Scale} (g : Data c) (f : Focus c)

def rate₁ : ℝ := g.h * (2 * g.F.credit) - c.k * (g.F.L : ℝ) + margin c.M

def rate₂ : ℝ :=
  g.F.h * (g.F.m * (2 * g.F.credit)) + c.k * (g.F.L : ℝ) + margin c.M

variable (p : Price ℚ g.Vertex)

private def line (t : Bool) (j : g.Rung) (x : g.F.Site) : g.Vertex := (g.level j t, x)

private def pairBill (j : g.Rung) :=
  g.F.catalyst p (line g false j) + g.F.catalyst p (line g true j)

private lemma bill_eq (j : g.Rung) :
    (∑ a, distOn p (g.rail j a)) = pairBill g p j := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

private lemma bill_nn (j : g.Rung) : 0 ≤ pairBill g p j :=
  add_nonneg
    (Finset.sum_nonneg (fun _ _ => p.nonneg _))
    (Finset.sum_nonneg (fun _ _ => p.nonneg _))

section Chain

variable (hp : ∀ a, 0 < g.cost a → distOn p (g.ends a) ≤ g.cost a)
include hp

private lemma hmove (i : g.Row) (x y : g.F.Site) :
    p.d (i, x) (i, y) ≤ g.fare x y :=
  hp (g.move (i, x, y)) (g.cost_pos _)

private lemma fits (t : Bool) (j : g.Rung) : g.F.Fits p (line g t j) :=
  fun x y => (hmove g p hp ..).trans (by exact_mod_cast g.fare_le x y)

private lemma bill_le (j : g.Rung) : pairBill g p j ≤ 2 * g.F.credit := by
  have row (t) : g.F.catalyst p (line g t j) ≤ g.F.credit := by
    calc
      _ ≤ ∑ _ : Fin c.k, 2 * (g.F.M : ℝ) := Finset.sum_le_sum fun i _ => by
        apply (fits g p hp t j ..).trans
        simp [g.F.cap_cost]
      _ = _ := by simp [Euc.Frame.credit]
  rw [two_mul]
  exact add_le_add (row _) (row _)

private lemma chain : g.F.Chain p (line g false) (line g true) where
  pair j := ⟨fits g p hp _ _, fits g p hp _ _, fun x => by
    rw [← Rat.cast_one]
    exact hp (g.link false (j, x)) (g.cost_pos _)⟩
  step i j eq x := by
    unfold line
    rw [show g.level i true = g.level j false from Fin.ext eq]
    apply (hmove g p hp ..).trans
    simp [Base.fare]
  closing i j hi hj x := by
    unfold line
    rw [show g.level i false = 0 from Fin.ext hi,
        show g.level j true = Fin.last _ from Fin.ext hj, ← Rat.cast_one]
    exact hp (g.link true (i, x)) (g.cost_pos _)

end Chain

/-- Frame edge inequality plus credit `y` for each bit of mark allowance. -/
lemma quote₁ : Quote g.market (g.order₁ f) (f.v * g.rate₁) := by
  constructor
  · refine mul_nonneg (by positivity) (add_nonneg (sub_nonneg.mpr ?_) margin_pos.le)
    unfold Euc.Frame.credit
    norm_cast
    (set_option backward.isDefEq.respectTransparency false in
     let qq2 := g.F
     let qq3 := 2 * qq2.M
     let qq4 := c.k * qq3
     let qq5 := 2 * qq4
     let qq6 := g.h * qq5
     let qq7 := c.k * qq2.L
     let qq9 := Oom.L c.k
     let qq10 := Oom.dot (Int.ofNat 1) qq9 Oom.dotZ
     let qq11 := Oom.dot (Int.negSucc 0) Oom.dotU qq10
     let qq13 := Oom.dot (Int.negSucc 0) qq9 Oom.dotZ
     let qq14 := Oom.dot (Int.negSucc 0) Oom.dotU qq13
     have qq17 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
     have qq18 := Oom.fuse_cancel _ _ _ _ _ _ qq17 qq9 (Int.negSucc 0) (Int.ofNat 1) rfl
     have qq19 := Oom.fuse_both _ _ _ _ _ _ qq18 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
     have qq23 := fun (qq8 : Oom.Miss false qq11 → False) (qq12 : Oom.Miss false qq14 → False) => have qq21 := (fun (qq16 : Oom.Holds false qq11) => have qq20 := (Oom.fuse_pos _ _ _ _ _ _ qq19 rfl rfl rfl false _ (Oom.miss_neg false
       (Int.negSucc 0) rfl) qq16 :); (qq12 qq20 :) :); (Oom.pivot _ _ (fun (qq15 : Oom.Miss false qq11) => qq8 qq15) qq21 :)
     let qq25 := Oom.dot (Int.ofNat 0) Oom.dotU qq10
     have qq30 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
     have qq31 := Oom.fuse_cancel _ _ _ _ _ _ qq30 qq9 (Int.negSucc 0) (Int.ofNat 1) rfl
     have qq32 := Oom.fuse_both _ _ _ _ _ _ qq31 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have qq36 := fun (qq24 : Oom.Miss false qq25 → False) (qq26 : Oom.Miss false qq11 → Oom.Miss false qq14 → False) (qq27 : Oom.Miss false qq11) => have qq34 := (fun (qq29 : Oom.Holds false qq25) =>
       have qq33 := (Oom.fuse_pos _ _ _ _ _ _ qq32 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) qq29 :); (qq26 qq27 qq33 :) :); (Oom.pivot _ _ (fun (qq28 : Oom.Miss false qq25) => qq24 qq28) qq34 :)
     have qq39 := fun (qq37 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq9 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.k_lower c) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ _ qq9 _ _ rfl) qq37)
     have qq40 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
     have qq41 := Oom.fuse_left _ _ _ _ _ _ qq40 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
     have qq42 := Oom.fuse_cancel _ _ _ _ _ _ qq41 qq9 (Int.ofNat 1) (Int.ofNat 1) rfl
     have qq43 := Oom.fuse_both _ _ _ _ _ _ qq42 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have qq44 := Oom.fuse_neg _ _ _ _ _ _ qq43 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ qq30 _ _ _ rfl) _ _ _ _ rfl) rfl rfl rfl _ _ Oom.miss_zero
       (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 rfl)))
     let qq46 := Oom.L qq2.M
     let qq47 := Oom.dot (Int.ofNat 1) qq46 qq10
     let qq48 := Oom.dot (Int.ofNat 0) Oom.dotU qq47
     let qq50 := Oom.dot (Int.negSucc 0) qq46 Oom.dotZ
     let qq51 := Oom.dot (Int.negSucc 0) Oom.dotU qq50
     let qq52 := Oom.dot (Int.negSucc 0) qq46 qq13
     let qq53 := Oom.dot (Int.negSucc 1) Oom.dotU qq52
     have qq58 := Oom.fuse_right _ _ _ _ _ _ qq30 qq9 (Int.ofNat 1) (Int.ofNat 1) rfl
     have qq59 := Oom.fuse_cancel _ _ _ _ _ _ qq58 qq46 (Int.negSucc 0) (Int.ofNat 1) rfl
     have qq60 := Oom.fuse_both _ _ _ _ _ _ qq59 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have qq62 := Oom.fuse_cancel _ _ _ _ _ _ qq18 qq46 (Int.negSucc 0) (Int.ofNat 1) rfl
     have qq63 := Oom.fuse_both _ _ _ _ _ _ qq62 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) rfl
     have qq67 := fun (qq45 : Oom.Miss false qq48 → False) (qq49 : Oom.Miss false qq51 → Oom.Miss false qq14 → Oom.Miss false qq53 → False) (qq54 : Oom.Miss false qq11) (qq55 : Oom.Miss false qq14) => have qq65 := (fun
       (qq57 : Oom.Holds false qq48) => have qq61 := (Oom.fuse_pos _ _ _ _ _ _ qq60 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ qq54 qq57 :); have qq64 := (Oom.fuse_pos _ _ _ _ _ _ qq63 rfl rfl rfl false _
       (Oom.miss_neg false (Int.negSucc 0) rfl) qq57 :); (qq49 qq61 qq55 qq64 :) :); (Oom.pivot _ _ (fun (qq56 : Oom.Miss false qq48) => qq45 qq56) qq65 :)
     let qq69 := Oom.L qq7
     let qq70 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq69 qq47)
     have qq75 := Oom.fuse_right _ _ _ _ _ _ qq58 qq46 (Int.ofNat 1) (Int.ofNat 1) rfl
     have qq76 := Oom.fuse_cancel _ _ _ _ _ _ qq75 qq69 (Int.ofNat 1) (Int.negSucc 0) rfl
     have qq77 := Oom.fuse_both _ _ _ _ _ _ qq76 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have qq81 := fun (qq68 : Oom.Miss false qq70 → False) (qq71 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq69 Oom.dotZ)) → False) (qq72 : Oom.Miss false qq48) => have qq79 := (fun
       (qq74 : Oom.Holds false qq70) => have qq78 := (Oom.fuse_pos _ _ _ _ _ _ qq77 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ qq72 qq74 :); (qq71 qq78 :) :);
       (Oom.pivot _ _ (fun (qq73 : Oom.Miss false qq70) => qq68 qq73) qq79 :)
     let qq83 := Oom.L qq2.L
     let qq85 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq69 Oom.dotZ)
     have qq87 := fun (qq82 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq69 (Oom.dot (Int.ofNat 1) qq83 qq10)))) (qq84 : Oom.Miss false qq85) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ qq7))
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ qq69 _ _ _ (@Oom.Order.step _ _ qq9 qq83 _ qq10 rfl) rfl) qq82) qq84
     have qq88 := Oom.fuse_cancel _ _ _ _ _ _ qq40 qq9 (Int.ofNat 1) (Int.ofNat 1) rfl
     have qq89 := Oom.fuse_right _ _ _ _ _ _ qq88 qq46 (Int.ofNat 1) (Int.negSucc 0) rfl
     have qq90 := Oom.fuse_left _ _ _ _ _ _ qq89 qq83 (Int.ofNat 1) (Int.ofNat 1) rfl
     have qq91 := Oom.fuse_cancel _ _ _ _ _ _ qq90 qq69 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have qq92 := Oom.fuse_both _ _ _ _ _ _ qq91 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have qq93 := Oom.fuse_cancel _ _ _ _ _ _ qq30 qq46 (Int.negSucc 0) (Int.ofNat 1) rfl
     have qq94 := Oom.fuse_cancel _ _ _ _ _ _ qq93 qq83 (Int.ofNat 1) (Int.negSucc 0) rfl
     have qq95 := Oom.fuse_both _ _ _ _ _ _ qq94 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     let qq96 := Oom.dot (Int.ofNat 1) qq46 Oom.dotZ
     let qq97 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq83 qq96)
     have qq98 := Oom.FM.Forward.toHolds _ qq97 (Oom.Laws.L_leRow _ _ (@Euc.Frame.le c.k qq2))
     have qq99 := Oom.fuse_pos _ _ _ _ _ _ qq95 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq98
     have qq100 := Oom.fuse_neg _ _ _ _ _ _ qq92 rfl rfl rfl false false qq99
     have qq101 := Oom.fuse_right _ _ _ _ _ _ qq40 qq9 (Int.ofNat 1) (Int.negSucc 0) rfl
     have qq102 := Oom.fuse_right _ _ _ _ _ _ qq101 qq46 (Int.ofNat 1) (Int.negSucc 0) rfl
     have qq103 := Oom.fuse_cancel _ _ _ _ _ _ qq102 qq69 (Int.negSucc 0) (Int.negSucc 0) rfl
     have qq104 := Oom.fuse_both _ _ _ _ _ _ qq103 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have qq105 := Oom.fuse_left _ _ _ _ _ _ qq30 qq9 (Int.negSucc 0) (Int.negSucc 0) rfl
     have qq106 := Oom.fuse_cancel _ _ _ _ _ _ qq105 qq46 (Int.negSucc 0) (Int.ofNat 1) rfl
     have qq107 := Oom.fuse_both _ _ _ _ _ _ qq106 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
     have qq108 := Oom.fuse_pos _ _ _ _ _ _ qq107 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ qq25 _ (@Oom.fuse_both _ _ _ qq13 qq10 _ qq31 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
       (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ qq25 (Oom.FM.Forward.lift1 _ _ qq39 qq44))) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
     have qq109 := Oom.fuse_neg _ _ _ _ _ _ qq104 rfl rfl rfl false false qq108
     let qq112 := Oom.L g.h
     let qq113 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq112 Oom.dotZ)
     let qq115 := Oom.dot (Int.negSucc 0) qq112 Oom.dotZ
     let qq116 := Oom.dot (Int.negSucc 0) Oom.dotU qq115
     have qq123 := Oom.fuse_cancel _ _ _ _ _ _ qq30 qq112 (Int.negSucc 0) (Int.ofNat 1) rfl
     have qq124 := Oom.fuse_both _ _ _ _ _ _ qq123 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have qq127 := fun (qq111 : Oom.Miss false qq113 → False) (qq114 : Oom.Miss false qq51 → Oom.Miss false qq14 → Oom.Miss false qq53 → Oom.Miss false qq116 → False) (qq117 : Oom.Miss false qq51) (qq118 : Oom.Miss false qq14)
       (qq119 : Oom.Miss false qq53) => have qq121 := (fun (qq120 : Oom.Miss false qq113) => qq111 qq120 :); have qq126 := (fun (qq122 : Oom.Holds false qq113) => have qq125 := (Oom.fuse_pos _ _ _ _ _ _ qq124 rfl rfl rfl false _
       (Oom.miss_neg false (Int.negSucc 0) rfl) qq122 :); (qq114 qq117 qq118 qq119 qq125 :) :); (Oom.pivot _ _ qq121 qq126 :)
     let qq129 := Oom.L qq2.h
     have qq131 := fun (qq128 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq112 (Oom.dot (Int.negSucc 0) qq129 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Base.h_min c.k c.M g.toBase) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ qq129 qq112 _ _ rfl) qq128)
     have qq134 := fun (qq132 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq129 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@h_pos c.k qq2) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ _ qq129 _ _ rfl) qq132)
     have qq135 := Oom.fuse_cancel _ _ _ _ _ _ qq41 qq129 (Int.ofNat 1) (Int.ofNat 1) rfl
     have qq136 := Oom.fuse_both _ _ _ _ _ _ qq135 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have qq137 := Oom.fuse_cancel _ _ _ _ _ _ qq30 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
     have qq138 := Oom.fuse_both _ _ _ _ _ _ qq137 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have qq139 := Oom.fuse_pos _ _ _ _ _ _ qq138 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
     have qq140 := Oom.fuse_neg _ _ _ _ _ _ qq136 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq139
     have qq141 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq134 qq140)
     have qq142 := Oom.fuse_cancel _ _ _ _ _ _ qq30 qq129 (Int.negSucc 0) (Int.ofNat 1) rfl
     have qq143 := Oom.fuse_both _ _ _ _ _ _ qq142 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have qq144 := Oom.fuse_pos _ _ _ _ _ _ qq143 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq141
     have qq145 := Oom.fuse_left _ _ _ _ _ _ qq40 qq129 (Int.negSucc 0) (Int.negSucc 0) rfl
     have qq146 := Oom.fuse_cancel _ _ _ _ _ _ qq145 qq112 (Int.ofNat 1) (Int.ofNat 1) rfl
     have qq147 := Oom.fuse_both _ _ _ _ _ _ qq146 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have qq148 := Oom.fuse_neg _ _ _ _ _ _ qq147 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq144
     let qq151 := Oom.dot (Int.negSucc 0) (Oom.L 2) qq50
     have qq159 := Oom.fuse_left _ _ _ _ _ _ qq30 qq46 (Int.negSucc 0) (Int.negSucc 0) rfl
     have qq160 := Oom.fuse_cancel _ _ _ _ _ _ qq159 (Oom.L 2) (Int.negSucc 0) (Int.ofNat 1) rfl
     have qq161 := Oom.fuse_both _ _ _ _ _ _ qq160 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
     have qq164 := Oom.fuse_left _ _ _ _ _ _ qq105 qq46 (Int.negSucc 0) (Int.negSucc 0) rfl
     have qq165 := Oom.fuse_cancel _ _ _ _ _ _ qq164 (Oom.L 2) (Int.negSucc 0) (Int.ofNat 1) rfl
     have qq166 := Oom.fuse_both _ _ _ _ _ _ qq165 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) rfl
     have qq168 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
     have qq169 := Oom.fuse_left _ _ _ _ _ _ qq168 qq9 (Int.negSucc 0) (Int.negSucc 0) rfl
     have qq170 := Oom.fuse_left _ _ _ _ _ _ qq169 qq46 (Int.negSucc 0) (Int.negSucc 0) rfl
     have qq171 := Oom.fuse_cancel _ _ _ _ _ _ qq170 (Oom.L 2) (Int.negSucc 1) (Int.ofNat 1) rfl
     have qq172 := Oom.fuse_both _ _ _ _ _ _ qq171 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 2) rfl
     have qq176 := Oom.fuse_left _ _ _ _ _ _ qq168 qq112 (Int.negSucc 0) (Int.negSucc 0) rfl
     have qq177 := Oom.fuse_cancel _ _ _ _ _ _ qq176 (Oom.L 2) (Int.negSucc 1) (Int.ofNat 1) rfl
     have qq178 := Oom.fuse_both _ _ _ _ _ _ qq177 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 1) rfl
     have qq182 := fun (qq149 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)) → False) (qq150 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
       (Oom.L 2) Oom.dotZ)) → Oom.Miss false qq51 → Oom.Miss false qq14 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU qq151) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
       (Oom.L 2) qq52)) → Oom.Miss false qq116 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L 2) qq52)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L 2) qq115)) → False)
       (qq152 : Oom.Miss false qq51) (qq153 : Oom.Miss false qq14) (qq154 : Oom.Miss false qq53) (qq155 : Oom.Miss false qq116) => have qq157 := (fun (qq156 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1)
       (Oom.L 2) Oom.dotZ))) => qq149 qq156 :); have qq162 := (Oom.weaken false false (Int.negSucc 1) (Int.negSucc 0) qq50 rfl qq152 :); have qq173 := (Oom.weaken false false (Int.negSucc 2) (Int.negSucc 1) qq52 rfl qq154 :);
       have qq175 := (Oom.weaken true false (Int.negSucc 1) (Int.negSucc 0) qq115 rfl qq155 :); have qq181 := (fun (qq158 : Oom.Holds false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ))) =>
       have qq163 := (Oom.fuse_pos _ _ _ _ _ _ qq161 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ qq162 qq158 :); have qq167 := (Oom.fuse_pos _ _ _ _ _ _ qq166 (@Eq.refl Bool true) (@Eq.refl Bool true)
       (@Eq.refl Bool true) false _ qq154 qq158 :); have qq174 := (Oom.fuse_pos _ _ _ _ _ _ qq172 rfl rfl rfl false _ qq173 qq158 :); have qq179 := (Oom.fuse_pos _ _ _ _ _ _ qq178 (@Eq.refl Bool true) (@Eq.refl Bool true)
       (@Eq.refl Bool true) true _ qq175 qq158 :); (qq150 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ qq17 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
       (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) qq158) qq152 qq153 qq163 qq167 qq155 qq174 qq179 :) :); (Oom.pivot _ _ qq157 qq181 :)
     have qq183 := Oom.Laws.L_num_lo _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
     let qq185 := Oom.L qq3
     let qq186 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq185 qq151)
     let qq188 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq185 Oom.dotZ)
     let qq189 := Oom.dot (Int.negSucc 0) qq185 qq13
     have qq201 := Oom.fuse_right _ _ _ _ _ _ qq30 qq46 (Int.negSucc 0) (Int.negSucc 0) rfl
     have qq202 := Oom.fuse_right _ _ _ _ _ _ qq201 (Oom.L 2) (Int.negSucc 0) (Int.negSucc 0) rfl
     have qq203 := Oom.fuse_cancel _ _ _ _ _ _ qq202 qq185 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have qq204 := Oom.fuse_both _ _ _ _ _ _ qq203 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have qq206 := Oom.fuse_right _ _ _ _ _ _ qq105 qq46 (Int.negSucc 0) (Int.negSucc 0) rfl
     have qq207 := Oom.fuse_right _ _ _ _ _ _ qq206 (Oom.L 2) (Int.negSucc 0) (Int.negSucc 0) rfl
     have qq208 := Oom.fuse_cancel _ _ _ _ _ _ qq207 qq185 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have qq209 := Oom.fuse_both _ _ _ _ _ _ qq208 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have qq211 := Oom.fuse_both _ _ _ _ _ _ qq206 (Oom.L 2) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) rfl
     have qq212 := Oom.fuse_cancel _ _ _ _ _ _ qq211 qq185 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have qq213 := Oom.fuse_both _ _ _ _ _ _ qq212 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have qq215 := Oom.fuse_cancel _ _ _ _ _ _ qq30 qq46 (Int.ofNat 1) (Int.negSucc 0) rfl
     have qq216 := Oom.fuse_left _ _ _ _ _ _ qq215 qq112 (Int.negSucc 0) (Int.negSucc 0) rfl
     have qq217 := Oom.fuse_both _ _ _ _ _ _ qq216 (Oom.L 2) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
     have qq218 := Oom.fuse_cancel _ _ _ _ _ _ qq217 qq185 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have qq219 := Oom.fuse_both _ _ _ _ _ _ qq218 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have qq222 := fun (qq184 : Oom.Miss false qq186 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ)) → Oom.Miss false qq51 → False)
       (qq187 : Oom.Miss false qq14 → Oom.Miss false qq188 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ)) → Oom.Miss false (Oom.dot
       (Int.negSucc 0) Oom.dotU qq189) → Oom.Miss false qq116 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq185 (Oom.dot (Int.negSucc 0) (Oom.L 2) qq13))) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU
       (Oom.dot (Int.negSucc 0) qq185 (Oom.dot (Int.negSucc 0) (Oom.L 2) (Oom.dot (Int.negSucc 0) qq112 qq96)))) → False) (qq190 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ)))
       (qq191 : Oom.Miss false qq51) (qq192 : Oom.Miss false qq14) (qq193 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU qq151)) (qq194 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) qq52)))
       (qq195 : Oom.Miss false qq116) (qq196 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L 2) qq52))) (qq197 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L 2) qq115))) =>
       have qq199 := (fun (qq198 : Oom.Miss false qq186) => qq184 qq198 qq190 qq191 :); have qq221 := (fun (qq200 : Oom.Holds false qq186) => have qq205 := (Oom.fuse_pos _ _ _ _ _ _ qq204 rfl rfl rfl false _ qq193 qq200 :);
       have qq210 := (Oom.fuse_pos _ _ _ _ _ _ qq209 rfl rfl rfl false _ qq194 qq200 :); have qq214 := (Oom.fuse_pos _ _ _ _ _ _ qq213 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ qq196 qq200 :);
       have qq220 := (Oom.fuse_pos _ _ _ _ _ _ qq219 rfl rfl rfl true _ qq197 qq200 :); (qq187 qq192 qq205 qq190 qq210 qq195 qq214 qq220 :) :); (Oom.pivot _ _ qq199 qq221 :)
     let qq224 := Oom.L qq4
     let qq225 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq224 qq189)
     let qq227 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq224 Oom.dotZ)
     let qq228 := Oom.dot (Int.negSucc 0) qq224 (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ)
     let qq229 := Oom.dot (Int.negSucc 0) qq112 qq47
     have qq240 := Oom.fuse_right _ _ _ _ _ _ qq30 qq9 (Int.negSucc 0) (Int.negSucc 0) rfl
     have qq241 := Oom.fuse_right _ _ _ _ _ _ qq240 qq185 (Int.negSucc 0) (Int.negSucc 0) rfl
     have qq242 := Oom.fuse_cancel _ _ _ _ _ _ qq241 qq224 (Int.negSucc 0) (Int.ofNat 1) rfl
     have qq243 := Oom.fuse_both _ _ _ _ _ _ qq242 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have qq245 := Oom.fuse_left _ _ _ _ _ _ qq240 (Oom.L 2) (Int.negSucc 0) (Int.negSucc 0) rfl
     have qq246 := Oom.fuse_right _ _ _ _ _ _ qq245 qq185 (Int.negSucc 0) (Int.negSucc 0) rfl
     have qq247 := Oom.fuse_cancel _ _ _ _ _ _ qq246 qq224 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have qq248 := Oom.fuse_both _ _ _ _ _ _ qq247 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have qq250 := Oom.fuse_cancel _ _ _ _ _ _ qq30 qq9 (Int.ofNat 1) (Int.negSucc 0) rfl
     have qq251 := Oom.fuse_left _ _ _ _ _ _ qq250 qq46 (Int.ofNat 1) (Int.ofNat 1) rfl
     have qq252 := Oom.fuse_left _ _ _ _ _ _ qq251 qq112 (Int.negSucc 0) (Int.negSucc 0) rfl
     have qq253 := Oom.fuse_left _ _ _ _ _ _ qq252 (Oom.L 2) (Int.negSucc 0) (Int.negSucc 0) rfl
     have qq254 := Oom.fuse_right _ _ _ _ _ _ qq253 qq185 (Int.negSucc 0) (Int.negSucc 0) rfl
     have qq255 := Oom.fuse_cancel _ _ _ _ _ _ qq254 qq224 (Int.negSucc 0) (Int.ofNat 1) rfl
     have qq256 := Oom.fuse_both _ _ _ _ _ _ qq255 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have qq259 := fun (qq223 : Oom.Miss false qq225 → Oom.Miss false qq14 → Oom.Miss false qq188 → False) (qq226 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
       (Oom.L 2) Oom.dotZ)) → Oom.Miss false qq227 → Oom.Miss false qq116 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU qq228) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq224 (Oom.dot (Int.negSucc 0)
       (Oom.L 2) qq229))) → False) (qq230 : Oom.Miss false qq14) (qq231 : Oom.Miss false qq188) (qq232 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ))) (qq233 : Oom.Miss false (Oom.dot
       (Int.negSucc 0) Oom.dotU qq189)) (qq234 : Oom.Miss false qq116) (qq235 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq185 (Oom.dot (Int.negSucc 0) (Oom.L 2) qq13)))) (qq236 : Oom.Miss true (Oom.dot
       (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq185 (Oom.dot (Int.negSucc 0) (Oom.L 2) (Oom.dot (Int.negSucc 0) qq112 qq96))))) => have qq238 := (fun (qq237 : Oom.Miss false qq225) => qq223 qq237 qq230 qq231 :); have qq258 := (fun
       (qq239 : Oom.Holds false qq225) => have qq244 := (Oom.fuse_pos _ _ _ _ _ _ qq243 rfl rfl rfl false _ qq233 qq239 :); have qq249 := (Oom.fuse_pos _ _ _ _ _ _ qq248 rfl rfl rfl false _ qq235 qq239 :);
       have qq257 := (Oom.fuse_pos _ _ _ _ _ _ qq256 rfl rfl rfl true _ qq236 qq239 :); (qq226 qq232 qq244 qq234 qq249 qq257 :) :); (Oom.pivot _ _ qq238 qq258 :)
     have qq264 := fun (qq260 : Oom.Miss false qq225) (qq261 : Oom.Miss false qq14) (qq262 : Oom.Miss false qq188) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ qq224 _ qq189 _
       (@Oom.Order.step _ _ qq9 qq185 _ qq13 rfl) rfl) qq260) qq261 qq262
     let qq266 := Oom.L qq5
     let qq267 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq266 qq228)
     let qq269 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq266 Oom.dotZ)
     have qq278 := Oom.fuse_right _ _ _ _ _ _ qq30 (Oom.L 2) (Int.negSucc 0) (Int.negSucc 0) rfl
     have qq279 := Oom.fuse_right _ _ _ _ _ _ qq278 qq224 (Int.negSucc 0) (Int.negSucc 0) rfl
     have qq280 := Oom.fuse_cancel _ _ _ _ _ _ qq279 qq266 (Int.negSucc 0) (Int.ofNat 1) rfl
     have qq281 := Oom.fuse_both _ _ _ _ _ _ qq280 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have qq283 := Oom.fuse_left _ _ _ _ _ _ qq30 qq9 (Int.ofNat 1) (Int.ofNat 1) rfl
     have qq284 := Oom.fuse_left _ _ _ _ _ _ qq283 qq46 (Int.ofNat 1) (Int.ofNat 1) rfl
     have qq285 := Oom.fuse_left _ _ _ _ _ _ qq284 qq112 (Int.negSucc 0) (Int.negSucc 0) rfl
     have qq286 := Oom.fuse_right _ _ _ _ _ _ qq285 (Oom.L 2) (Int.negSucc 0) (Int.negSucc 0) rfl
     have qq287 := Oom.fuse_right _ _ _ _ _ _ qq286 qq224 (Int.negSucc 0) (Int.negSucc 0) rfl
     have qq288 := Oom.fuse_cancel _ _ _ _ _ _ qq287 qq266 (Int.negSucc 0) (Int.ofNat 1) rfl
     have qq289 := Oom.fuse_both _ _ _ _ _ _ qq288 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have qq292 := fun (qq265 : Oom.Miss false qq267 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ)) → Oom.Miss false qq227 → False)
       (qq268 : Oom.Miss false qq116 → Oom.Miss false qq269 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq266 qq229)) → False) (qq270 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
       (Oom.L 2) Oom.dotZ))) (qq271 : Oom.Miss false qq227) (qq272 : Oom.Miss false qq116) (qq273 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU qq228)) (qq274 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
       (Int.negSucc 0) qq224 (Oom.dot (Int.negSucc 0) (Oom.L 2) qq229)))) => have qq276 := (fun (qq275 : Oom.Miss false qq267) => qq265 qq275 qq270 qq271 :); have qq291 := (fun (qq277 : Oom.Holds false qq267) =>
       have qq282 := (Oom.fuse_pos _ _ _ _ _ _ qq281 rfl rfl rfl false _ qq273 qq277 :); have qq290 := (Oom.fuse_pos _ _ _ _ _ _ qq289 rfl rfl rfl true _ qq274 qq277 :); (qq268 qq272 qq282 qq290 :) :); (Oom.pivot _ _ qq276 qq291 :)
     have qq297 := fun (qq293 : Oom.Miss false qq267) (qq294 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ))) (qq295 : Oom.Miss false qq227) => Oom.Laws.L_mulRow_lo _ _ _ rfl
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ qq266 _ qq228 _ (@Oom.Order.step _ _ _ qq224 _ _ rfl) rfl) qq293) qq294 qq295
     let qq299 := Oom.L qq6
     let qq300 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq299 (Oom.dot (Int.negSucc 0) qq266 qq115))
     have qq308 := Oom.fuse_right _ _ _ _ _ _ qq284 qq112 (Int.negSucc 0) (Int.negSucc 0) rfl
     have qq309 := Oom.fuse_right _ _ _ _ _ _ qq308 qq266 (Int.negSucc 0) (Int.negSucc 0) rfl
     have qq310 := Oom.fuse_cancel _ _ _ _ _ _ qq309 qq299 (Int.negSucc 0) (Int.ofNat 1) rfl
     have qq311 := Oom.fuse_both _ _ _ _ _ _ qq310 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have qq314 := fun (qq298 : Oom.Miss false qq300 → Oom.Miss false qq116 → Oom.Miss false qq269 → False) (qq301 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq299 qq47)) → False) (qq302 : Oom.Miss false qq116)
       (qq303 : Oom.Miss false qq269) (qq304 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq266 qq229))) => have qq306 := (fun (qq305 : Oom.Miss false qq300) => qq298 qq305 qq302 qq303 :); have qq313 := (fun
       (qq307 : Oom.Holds false qq300) => have qq312 := (Oom.fuse_pos _ _ _ _ _ _ qq311 rfl rfl rfl true _ qq304 qq307 :); (qq301 qq312 :) :); (Oom.pivot _ _ qq306 qq313 :)
     have qq319 := fun (qq315 : Oom.Miss false qq300) (qq316 : Oom.Miss false qq116) (qq317 : Oom.Miss false qq269) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ qq299 _ _ _
       (@Oom.Order.step _ _ qq112 qq266 _ qq115 rfl) rfl) qq315) qq316 qq317
     have qq325 := Oom.fuse_left _ _ _ _ _ _ qq75 qq299 (Int.negSucc 0) (Int.negSucc 0) rfl
     have qq326 := Oom.fuse_cancel _ _ _ _ _ _ qq325 qq69 (Int.ofNat 1) (Int.negSucc 0) rfl
     have qq327 := Oom.fuse_both _ _ _ _ _ _ qq326 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have qq331 := fun (qq320 : Oom.Miss false qq70 → False) (qq321 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq69 (Oom.dot (Int.negSucc 0) qq299 Oom.dotZ))) → False) (qq322 : Oom.Miss true (Oom.dot
       (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq299 qq47))) => have qq329 := (fun (qq324 : Oom.Holds false qq70) => have qq328 := (Oom.fuse_pos _ _ _ _ _ _ qq327 (@Eq.refl Bool true) (@Eq.refl Bool true)
       (@Eq.refl Bool true) true _ qq322 qq324 :); (qq321 qq328 :) :); (Oom.pivot _ _ (fun (qq323 : Oom.Miss false qq70) => qq320 qq323) qq329 :)
     let qq341 := Oom.dot (Int.ofNat 0) Oom.dotU qq96
     have qq347 := Oom.fuse_both _ _ _ _ _ _ qq93 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have qq349 := Oom.fuse_both _ _ _ _ _ _ qq106 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
     have qq353 := fun (qq340 : Oom.Miss false qq341 → False) (qq342 : Oom.Miss false qq51 → Oom.Miss false qq14 → Oom.Miss false qq53 → False) (qq343 : Oom.Miss false qq14) => have qq345 := (fun (qq344 : Oom.Miss false qq341) =>
       qq340 qq344 :); have qq350 := (Oom.weaken false false (Int.negSucc 1) (Int.negSucc 0) qq13 rfl qq343 :); have qq352 := (fun (qq346 : Oom.Holds false qq341) => have qq348 := (Oom.fuse_pos _ _ _ _ _ _ qq347 (@Eq.refl Bool true)
       (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) qq346 :); have qq351 := (Oom.fuse_pos _ _ _ _ _ _ qq349 rfl rfl rfl false _ qq350 qq346 :); (qq342 qq348 qq343 qq351 :) :);
       (Oom.pivot _ _ qq345 qq352 :)
     have qq359 := Oom.fuse_right _ _ _ _ _ _ qq30 qq46 (Int.ofNat 1) (Int.ofNat 1) rfl
     have qq360 := Oom.fuse_cancel _ _ _ _ _ _ qq359 qq83 (Int.ofNat 1) (Int.negSucc 0) rfl
     have qq361 := Oom.fuse_both _ _ _ _ _ _ qq360 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have qq365 := fun (qq354 : Oom.Miss false qq97 → False) (qq355 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq83 Oom.dotZ)) → False) (qq356 : Oom.Miss false qq341) => have qq363 := (fun
       (qq358 : Oom.Holds false qq97) => have qq362 := (Oom.fuse_pos _ _ _ _ _ _ qq361 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ qq356 qq358 :); (qq355 qq362 :) :);
       (Oom.pivot _ _ (fun (qq357 : Oom.Miss false qq97) => qq354 qq357) qq363 :)
     have qq374 := fun (qq366 : Oom.Miss false qq85 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq83 Oom.dotZ)) → False) (qq367 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
       (Int.ofNat 1) qq69 Oom.dotZ)) → False) (qq368 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq83 Oom.dotZ))) => have qq370 := (fun (qq369 : Oom.Miss false qq85) => qq366 qq369 qq368 :); have qq373 := (fun
       (qq371 : Oom.Holds false qq85) => qq367 (@Oom.fuse_pos _ _ _ _ qq85 _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ qq30 qq69 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true)
       (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) qq371) :); (Oom.pivot _ _ qq370 qq373 :)
     have qq375 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ qq7))
     have qq379 := fun (qq1 : Nat.lt qq6 qq7) => have qq110 := (Oom.combine _ _ _ qq81 (Oom.FM.Forward.lift2 _ _ _ qq87 qq100 qq109) (And.right (Oom.Laws.L_ltRow _ _ qq1)) :); have qq334 := (fun (qq332 : Oom.Miss true (Oom.dot
       (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq69 (Oom.dot (Int.negSucc 0) qq299 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ qq1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ qq299 qq69 _ _ rfl) qq332) :);
       have qq335 := (Oom.combine _ _ _ qq331 (Oom.FM.Forward.lift2 _ _ _ qq87 qq100 qq109) qq334 :); have qq336 := (Oom.combine _ _ _ qq292 qq297 (Oom.combine _ _ _ qq314 qq319 qq335) :); have qq337 := (Oom.combine _ _ _ qq222
       (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ qq3)) (Oom.combine _ _ _ qq259 qq264 qq336) :); have qq338 := (Oom.combine _ _ _ qq127 (Oom.FM.Forward.lift1 _ _ qq131 qq148) (Oom.combine _ _ _ qq182 qq183 qq337) :);
       have qq339 := (Oom.combine _ _ _ qq36 (Oom.FM.Forward.lift1 _ _ qq39 qq44) (Oom.combine _ _ _ qq67 qq110 qq338) :); have qq376 := (Oom.combine _ _ _ qq374 (And.right qq375) (And.right (Oom.Laws.L_ltRow _ _ qq1)) :);
       have qq377 := (Oom.combine _ _ _ qq365 (Oom.Laws.L_leRow _ _ (@Euc.Frame.le c.k qq2)) qq376 :); (Oom.combine _ _ _ qq23 qq339 (Oom.combine _ _ _ qq353 qq377 qq338) :)
     exact Nat.le_of_not_gt qq379)
  intro p y _ hp hy
  let r := line g false g.first
  let s := line g true g.first
  let payload := p.d (r g.F.center) (s g.F.center)
  let bill := pairBill g p g.first
  have edge : payload + g.h * bill ≤ g.rate₁ + c.k * y := by
    obtain ⟨a, h⟩ := g.valid.edge p r s ((chain g p hp).pair g.first)
    change payload + g.F.h * bill ≤ _ at h
    have probe : g.F.probe p r s a ≤ y := hy (g.bridge a) rfl
    have diff : 0 ≤ (g.h : ℝ) - g.F.h := sub_nonneg.mpr (by exact_mod_cast g.h_le)
    have pad : bill ≤ _ := bill_le g p hp g.first
    unfold rate₁
    linear_combination h + ((g.h : ℝ) - g.F.h) * pad + (c.k : ℝ) * probe
  rw [Fintype.sum_sum_type, Fintype.sum_unique]
  change f.v * payload + (∑ a, g.cap₁ f * distOn p (g.rail g.first a)) ≤
    f.v * g.rate₁ + ↑(c.k * f.v) * y
  rw [← Finset.mul_sum, bill_eq, cap₁]
  rw [← show bill = pairBill g p g.first from rfl]
  rw [Nat.cast_mul, Nat.cast_mul]
  linear_combination (f.v : ℝ) * edge

/-- Chain inequality, testing the direction maximizing summed diagonal lengths.
Rounding loss included in the excess term. -/
lemma quote₂ (C : g.Color) (safe : g.Safe f C) :
    Quote g.market (g.order₂ f C) ((f.v + (g.excess f : ℝ)) * g.rate₂) := by
  constructor
  · have := margin_pos (M := c.M)
    unfold rate₂ Euc.Frame.credit
    positivity
  intro p y _ hp _
  let test (a : Dir c.k) := ∑ j, distOn p (g.diag j a)
  let bill := ∑ j, pairBill g p j
  have bn : 0 ≤ bill := Finset.sum_nonneg fun _ _ => bill_nn ..
  have : Nonempty (Dir c.k) := ⟨false, 0, c.k_lower⟩
  obtain ⟨a, amax⟩ := Finite.exists_max test
  have cn : 0 ≤ test a := Finset.sum_nonneg fun _ _ => p.nonneg _
  have fair : c.k / (g.F.m : ℝ) * test a + g.F.h * bill ≤ g.rate₂ :=
    g.valid.chain p _ _ (chain g p hp) a
  let v := f.v + (g.excess f : ℝ)
  have vn : (f.v : ℝ) ≤ v := by simp [v]
  have sw : ∑ b, (g.stock f C b : ℝ) ≤ c.k / (g.F.m : ℝ) * v := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀' (by exact_mod_cast g.F.m_pos)).mpr
    rw [Finset.mul_sum]
    unfold v
    exact_mod_cast safe
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type
    (α₁ := g.Rung)]
  change (∑ b, ∑ j, g.stock f C b * distOn p (g.diag j b))
      + (∑ j, ∑ b, g.cap₂ f * distOn p (g.rail j b)) ≤
    v * g.rate₂ + (↑(0 : ℕ)) * y
  simp only [← Finset.mul_sum, bill_eq, cap₂, Nat.cast_mul, Nat.cast_zero, zero_mul, add_zero]
  calc
    (∑ b, g.stock f C b * test b) + (f.v * (g.F.h : ℝ)) * bill
      ≤ (∑ b, g.stock f C b * test a) + (v * g.F.h) * bill := by
        gcongr with b
        exact amax b
    _ ≤ (c.k / (g.F.m : ℝ) * v) * test a + (v * g.F.h) * bill := by
      rw [← Finset.sum_mul]
      gcongr
    _ ≤ _ := by linear_combination v * fair

def meter (K : g.K₁ f) (H : g.K₂ f) : Meter :=
  fun i j => if i then (if j then H.hi.val else H.lo.val)
    else (if j then K.hi.val else K.lo.val)

set_option maxHeartbeats 4000000 in
lemma meter_le (K : g.K₁ f) (H : g.K₂ f) (i j) :
    g.meter f K H i j ≤ book₂ f := by
  unfold meter
  split_ifs <;> exact le_trans (Nat.le_of_lt_succ (Fin.isLt _)) (by (first
                                                                     | (set_option backward.isDefEq.respectTransparency false in
                                                                        exact Nat.le_refl (book₂ f))
                                                                     | (set_option backward.isDefEq.respectTransparency false in
                                                                        have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                        let q3 := Oom.V f.bits
                                                                        have q4 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        let q5 := Oom.V c.R
                                                                        have q6 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.ofNat 1000) (Int.negSucc 999) rfl
                                                                        let q7 := Oom.V c.S
                                                                        have q8 := Oom.fuse_right _ _ _ _ _ _ q6 q7 (Int.ofNat 104) (Int.negSucc 103) rfl
                                                                        let q9 := c.r ^ shield 1000
                                                                        let q10 := Oom.L (f.w * q9)
                                                                        have q11 := Oom.fuse_left _ _ _ _ _ _ q8 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q12 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (book₁ f)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q13 := Oom.fuse_both _ _ _ _ _ _ q12 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                        have q14 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                        have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 q5 (Int.negSucc 999) (Int.ofNat 1000) rfl
                                                                        have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 q7 (Int.negSucc 103) (Int.ofNat 104) rfl
                                                                        have q18 := Oom.fuse_cancel _ _ _ _ _ _ q17 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q19 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                        let q21 := Oom.L q9
                                                                        let q22 := Oom.L f.w
                                                                        have q25 := fun (q20 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q10 (Oom.dot (Int.ofNat 1) q21 (Oom.dot (Int.ofNat 1) q22 Oom.dotZ)))))
                                                                          (q23 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q10 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q9 _ rfl)
                                                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q10 _ _ _ (@Oom.Order.step _ _ q22 q21 _ _ rfl) rfl) q20) q23
                                                                        have q26 := Oom.fuse_left _ _ _ _ _ _ q8 q22 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q27 := Oom.fuse_left _ _ _ _ _ _ q26 q21 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                        have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q10 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q30 := Oom.fuse_left _ _ _ _ _ _ q14 q3 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 q5 (Int.negSucc 999) (Int.ofNat 1000) rfl
                                                                        have q32 := Oom.fuse_left _ _ _ _ _ _ q31 q7 (Int.negSucc 103) (Int.negSucc 103) rfl
                                                                        have q33 := Oom.fuse_left _ _ _ _ _ _ q32 q22 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                        have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 q21 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                        have q36 := Oom.fuse_right _ _ _ _ _ _ q4 q7 (Int.ofNat 104) (Int.negSucc 103) rfl
                                                                        let q37 := c.s ^ shield 104
                                                                        let q38 := Oom.L (f.d * q37)
                                                                        have q39 := Oom.fuse_left _ _ _ _ _ _ q36 q38 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 q22 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        let q43 := Oom.L q37
                                                                        let q44 := Oom.L f.d
                                                                        let q46 := Oom.dot (Int.negSucc 0) q38 Oom.dotZ
                                                                        have q48 := fun (q42 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q38 (Oom.dot (Int.ofNat 1) q43 (Oom.dot (Int.ofNat 1) q44 Oom.dotZ)))))
                                                                          (q45 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q46)) => And.left (@Oom.Laws.L_mulRow_up _ q37 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q38 _ _ _
                                                                          (@Oom.Order.step _ _ q44 q43 _ _ rfl) rfl) q42) q45
                                                                        have q49 := Oom.fuse_left _ _ _ _ _ _ q36 q44 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q50 := Oom.fuse_left _ _ _ _ _ _ q49 q43 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                        have q51 := Oom.fuse_cancel _ _ _ _ _ _ q50 q38 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q53 := Oom.fuse_cancel _ _ _ _ _ _ q30 q7 (Int.negSucc 103) (Int.ofNat 104) rfl
                                                                        have q54 := Oom.fuse_left _ _ _ _ _ _ q53 q44 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q55 := Oom.fuse_cancel _ _ _ _ _ _ q54 q43 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q57 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Focus.binary c f))
                                                                        let q58 := Oom.L (2 ^ f.bits)
                                                                        have q59 := Oom.fuse_left _ _ _ _ _ _ q4 q58 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q60 := Oom.fuse_cancel _ _ _ _ _ _ q59 q44 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q62 := Oom.fuse_cancel _ _ _ _ _ _ q15 q58 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                        have q64 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ f.bits))
                                                                        have q65 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q58 (Oom.dot (Int.ofNat 1) q3 Oom.dotZ))) q64
                                                                        have q66 := Oom.fuse_pos _ _ _ _ _ _ q63 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q65
                                                                        have q67 := Oom.fuse_neg _ _ _ _ _ _ q61 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q66
                                                                        have q68 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q44 (Oom.dot (Int.ofNat 1) q58 Oom.dotZ)))) _ q57 q67
                                                                        have q69 := Oom.fuse_cancel _ _ _ _ _ _ q15 q44 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q70 := Oom.fuse_both _ _ _ _ _ _ q69 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                        have q71 := Oom.fuse_pos _ _ _ _ _ _ q70 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q68)
                                                                        have q72 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q37) _ (shield_eq 104) (@Eq.refl Bool true)
                                                                        have q73 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 104)
                                                                        have q74 := Oom.fuse_right _ _ _ _ _ _ q73 q7 (Int.ofNat 104) (Int.negSucc 0) rfl
                                                                        let q75 := Oom.L c.s
                                                                        have q76 := Oom.fuse_left _ _ _ _ _ _ q74 q75 (Int.ofNat 104) (Int.ofNat 1) rfl
                                                                        have q77 := Oom.fuse_cancel _ _ _ _ _ _ q76 q43 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q78 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                        have q79 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
                                                                        have q80 := Oom.fuse_right _ _ _ _ _ _ q2 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        let q81 := Oom.L (2 ^ c.S)
                                                                        have q82 := Oom.fuse_left _ _ _ _ _ _ q80 q81 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q83 := Oom.fuse_cancel _ _ _ _ _ _ q82 q75 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q84 := Oom.fuse_both _ _ _ _ _ _ q83 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q85 := Oom.fuse_cancel _ _ _ _ _ _ q14 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q86 := Oom.fuse_cancel _ _ _ _ _ _ q85 q81 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                        have q88 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q81 (Oom.dot (Int.ofNat 1) q7 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _
                                                                          (@Eq.refl ℕ (2 ^ c.S)))
                                                                        have q89 := Oom.fuse_pos _ _ _ _ _ _ q87 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q88
                                                                        have q90 := Oom.fuse_neg _ _ _ _ _ _ q84 rfl rfl rfl false false q89
                                                                        have q91 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q75 (Oom.dot (Int.ofNat 1) q81 Oom.dotZ)))) _ q79 q90
                                                                        have q92 := Oom.fuse_cancel _ _ _ _ _ _ q85 q75 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                        have q94 := Oom.fuse_pos _ _ _ _ _ _ q93 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q91)
                                                                        have q95 := Oom.fuse_neg _ _ _ _ _ _ q78 rfl rfl rfl false false q94
                                                                        have q96 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104) (Int.ofNat 1)
                                                                        have q97 := Oom.fuse_right _ _ _ _ _ _ q96 q5 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 103999999999999999999999999999999999999) rfl
                                                                        have q98 := Oom.fuse_cancel _ _ _ _ _ _ q97 q7 (Int.negSucc 103) (Int.ofNat 1) rfl
                                                                        have q99 := Oom.fuse_both _ _ _ _ _ _ q98 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                        let q101 := Oom.V (shield 1000000000000000000 * c.R0)
                                                                        have q103 := fun (q100 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 0) q101 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                          (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q101 q5 _ _ rfl) q100)
                                                                        have q104 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                                        have q105 := Oom.fuse_left _ _ _ _ _ _ q104 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                        have q106 := Oom.fuse_cancel _ _ _ _ _ _ q105 q101 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q107 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                        have q108 := Oom.fuse_both _ _ _ _ _ _ q106 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                          (Int.ofNat 1000000000000000000000000000000000000) q107
                                                                        have q109 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999)
                                                                          (Int.ofNat 0) rfl
                                                                        let q112 := Oom.V (shield 1000000000000000000 * c.M)
                                                                        have q114 := fun (q111 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q112 Oom.dotZ)))) =>
                                                                          Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q112 _ _ _ rfl) q111)
                                                                        have q115 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q116 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                                        have q119 := fun (q117 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V
                                                                          (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q117)
                                                                        have q120 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                                        have q121 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ))
                                                                          (And.right q120)
                                                                        have q122 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q123 := Oom.fuse_both _ _ _ _ _ _ q122 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                                        have q124 := Oom.fuse_pos _ _ _ _ _ _ q123 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q121
                                                                        have q125 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q126 := Oom.fuse_cancel _ _ _ _ _ _ q125 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q127 := Oom.fuse_both _ _ _ _ _ _ q126 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ
                                                                          (Int.ofNat 1000000000000000000))
                                                                        have q128 := Oom.fuse_neg _ _ _ _ _ _ q127 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q124
                                                                        have q129 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q119 q128)
                                                                        have q130 := Oom.fuse_pos _ _ _ _ _ _ q116 rfl rfl rfl true _ Oom.miss_zero q129
                                                                        have q131 := Oom.fuse_left _ _ _ _ _ _ q104 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                        have q132 := Oom.fuse_cancel _ _ _ _ _ _ q131 q112 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q133 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                                        have q134 := Oom.fuse_both _ _ _ _ _ _ q132 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q133
                                                                        have q135 := Oom.fuse_neg _ _ _ _ _ _ q134 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q130
                                                                        have q136 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q112 (Oom.dot (Int.negSucc 999999999999999999)
                                                                          (Oom.V c.M) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q135
                                                                        have q137 := Oom.fuse_cancel _ _ _ _ _ _ q14 q112 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999)
                                                                          (Int.ofNat 0) rfl
                                                                        have q139 := Oom.fuse_pos _ _ _ _ _ _ q138 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q136)
                                                                        have q140 := Oom.fuse_left _ _ _ _ _ _ q2 q112 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q141 := Oom.fuse_cancel _ _ _ _ _ _ q140 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q142 := Oom.fuse_both _ _ _ _ _ _ q141 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999)
                                                                          (Int.ofNat 1000000000000000000000000000000000000) q133
                                                                        have q143 := Oom.fuse_neg _ _ _ _ _ _ q142 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q139
                                                                        have q144 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q114 q143)
                                                                        have q145 := Oom.fuse_pos _ _ _ _ _ _ q110 rfl rfl rfl true _ Oom.miss_zero q144
                                                                        have q146 := Oom.fuse_neg _ _ _ _ _ _ q108 rfl rfl rfl false false q145
                                                                        have q147 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q101 (Oom.dot (Int.negSucc 999999999999999999)
                                                                          (Oom.V c.R0) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q146
                                                                        have q148 := Oom.fuse_cancel _ _ _ _ _ _ q14 q101 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q149 := Oom.fuse_both _ _ _ _ _ _ q148 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                        have q150 := Oom.fuse_pos _ _ _ _ _ _ q149 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q147)
                                                                        have q151 := Oom.fuse_left _ _ _ _ _ _ q2 q101 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q152 := Oom.fuse_cancel _ _ _ _ _ _ q151 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q153 := Oom.fuse_both _ _ _ _ _ _ q152 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q107
                                                                        have q154 := Oom.fuse_neg _ _ _ _ _ _ q153 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q150
                                                                        have q155 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q103 q154)
                                                                        have q156 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000)
                                                                          (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                        have q157 := Oom.fuse_cancel _ _ _ _ _ _ q156 q5 (Int.negSucc 103999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q158 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                        have q159 := Oom.fuse_both _ _ _ _ _ _ q157 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q158
                                                                        have q160 := Oom.fuse_pos _ _ _ _ _ _ q159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q155
                                                                        let q162 := Oom.V (shield 1000000000000000000 * c.dS)
                                                                        have q164 := fun (q161 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 (Oom.dot (Int.negSucc 0) q162 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                          (Scale.S_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q162 q7 _ _ rfl) q161)
                                                                        have q165 := Oom.fuse_right _ _ _ _ _ _ q2 q5 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                                        have q166 := Oom.fuse_left _ _ _ _ _ _ q165 q162 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q167 := Oom.fuse_cancel _ _ _ _ _ _ q166 q7 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q168 := Oom.fuse_both _ _ _ _ _ _ q167 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q169 := Oom.fuse_right _ _ _ _ _ _ q104 q5 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                        let q170 := Oom.V c.dS
                                                                        have q171 := Oom.fuse_left _ _ _ _ _ _ q169 q170 (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                        have q172 := Oom.fuse_cancel _ _ _ _ _ _ q171 q162 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q173 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        let q175 := Oom.V (shield 1000000000000000000 * c.R)
                                                                        have q177 := fun (q174 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q170 (Oom.dot (Int.negSucc 0) q175 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                          (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q175 q170 _ _ rfl) q174)
                                                                        have q178 := Oom.fuse_right _ _ _ _ _ _ q2 q5 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                        have q179 := Oom.fuse_left _ _ _ _ _ _ q178 q175 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q180 := Oom.fuse_cancel _ _ _ _ _ _ q179 q170 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q181 := Oom.fuse_both _ _ _ _ _ _ q180 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q182 := Oom.fuse_cancel _ _ _ _ _ _ q14 q5 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                                        have q183 := Oom.fuse_cancel _ _ _ _ _ _ q182 q175 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q184 := Oom.fuse_both _ _ _ _ _ _ q183 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q185 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q175 (Oom.dot (Int.negSucc 999999999999999999) q5 Oom.dotZ)))
                                                                          (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                                        have q186 := Oom.fuse_pos _ _ _ _ _ _ q184 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q185
                                                                        have q187 := Oom.fuse_neg _ _ _ _ _ _ q181 rfl rfl rfl false false q186
                                                                        have q188 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q177 q187)
                                                                        have q189 := Oom.fuse_cancel _ _ _ _ _ _ q182 q170 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q190 := Oom.fuse_both _ _ _ _ _ _ q189 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q191 := Oom.fuse_pos _ _ _ _ _ _ q190 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q188
                                                                        have q192 := Oom.fuse_neg _ _ _ _ _ _ q173 rfl rfl rfl false false q191
                                                                        have q193 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q162 (Oom.dot
                                                                          (Int.negSucc 999999999999999999) q170 Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q192
                                                                        have q194 := Oom.fuse_cancel _ _ _ _ _ _ q14 q5 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                                        have q195 := Oom.fuse_cancel _ _ _ _ _ _ q194 q162 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q196 := Oom.fuse_both _ _ _ _ _ _ q195 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q197 := Oom.fuse_pos _ _ _ _ _ _ q196 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q193)
                                                                        have q198 := Oom.fuse_neg _ _ _ _ _ _ q168 rfl rfl rfl false false q197
                                                                        have q199 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q164 q198)
                                                                        have q200 := Oom.fuse_pos _ _ _ _ _ _ q99 rfl rfl rfl true _ q160 q199
                                                                        have q201 := Oom.fuse_right _ _ _ _ _ _ q2 q7 (Int.ofNat 104) (Int.negSucc 103) rfl
                                                                        have q202 := Oom.fuse_cancel _ _ _ _ _ _ q201 q43 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q203 := Oom.fuse_both _ _ _ _ _ _ q202 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                        have q204 := Oom.fuse_neg _ _ _ _ _ _ q203 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q200
                                                                        let q205 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q43 Oom.dotZ)
                                                                        have q206 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q43 (Oom.dot (Int.ofNat 104) q75 Oom.dotZ))))
                                                                          (Oom.Miss false q205) _ q72 q95 q204
                                                                        have q207 := Oom.fuse_pos _ _ _ _ _ _ q56 rfl rfl rfl true _ q71 (Oom.FM.Forward.toHolds _ _ q206)
                                                                        have q208 := Oom.fuse_neg _ _ _ _ _ _ q52 rfl rfl rfl false false q207
                                                                        have q209 := Oom.fuse_left _ _ _ _ _ _ q96 q3 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q210 := Oom.fuse_right _ _ _ _ _ _ q209 q5 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 103999999999999999999999999999999999999) rfl
                                                                        have q211 := Oom.fuse_cancel _ _ _ _ _ _ q210 q7 (Int.negSucc 103) (Int.ofNat 1) rfl
                                                                        have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                        have q213 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000) (Int.ofNat 1)
                                                                        have q214 := Oom.fuse_left _ _ _ _ _ _ q213 q3 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q215 := Oom.fuse_cancel _ _ _ _ _ _ q214 q5 (Int.negSucc 103999999999999999999999999999999999999) (Int.ofNat 1) rfl
                                                                        have q216 := Oom.fuse_both _ _ _ _ _ _ q215 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                          (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                                                        have q217 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                        have q218 := Oom.fuse_cancel _ _ _ _ _ _ q217 q3 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q219 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                          (Int.ofNat 0) (Int.negSucc 0) q158
                                                                        have q220 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor f.bits)
                                                                        have q221 := Oom.fuse_pos _ _ _ _ _ _ q219 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q220
                                                                        have q222 := Oom.fuse_pos _ _ _ _ _ _ q216 rfl rfl rfl true _ q221 q155
                                                                        have q223 := Oom.fuse_pos _ _ _ _ _ _ q212 rfl rfl rfl true _ q222 q199
                                                                        have q224 := Oom.fuse_cancel _ _ _ _ _ _ q36 q38 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q225 := Oom.fuse_both _ _ _ _ _ _ q224 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                        have q226 := Oom.fuse_neg _ _ _ _ _ _ q225 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q223
                                                                        have q227 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q48 q208 q226)
                                                                        have q228 := Oom.fuse_cancel _ _ _ _ _ _ q15 q7 (Int.negSucc 103) (Int.ofNat 104) rfl
                                                                        have q229 := Oom.fuse_cancel _ _ _ _ _ _ q228 q38 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q230 := Oom.fuse_both _ _ _ _ _ _ q229 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q231 := Oom.fuse_pos _ _ _ _ _ _ q230 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q227
                                                                        have q232 := Oom.fuse_neg _ _ _ _ _ _ q41 rfl rfl rfl false false q231
                                                                        have q233 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q22 (Oom.dot (Int.ofNat 1) q38 Oom.dotZ)))) _
                                                                          (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Focus.w_eq c f))) q232
                                                                        have q234 := Oom.fuse_cancel _ _ _ _ _ _ q228 q22 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q235 := Oom.fuse_both _ _ _ _ _ _ q234 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q236 := Oom.fuse_pos _ _ _ _ _ _ q235 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q233)
                                                                        have q237 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q9) _ (shield_eq 1000) (@Eq.refl Bool true)
                                                                        have q238 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000)
                                                                        have q239 := Oom.fuse_right _ _ _ _ _ _ q238 q5 (Int.ofNat 1000) (Int.negSucc 0) rfl
                                                                        have q240 := Oom.fuse_left _ _ _ _ _ _ q239 (Oom.L c.r) (Int.ofNat 1000) (Int.ofNat 1) rfl
                                                                        have q241 := Oom.fuse_cancel _ _ _ _ _ _ q240 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q242 := Oom.fuse_both _ _ _ _ _ _ q241 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                        have q243 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r_eq c))
                                                                        have q244 := Oom.fuse_right _ _ _ _ _ _ q2 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        let q245 := Oom.L (2 ^ c.R)
                                                                        have q246 := Oom.fuse_left _ _ _ _ _ _ q244 q245 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q247 := Oom.fuse_cancel _ _ _ _ _ _ q246 (Oom.L c.r) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q248 := Oom.fuse_both _ _ _ _ _ _ q247 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q249 := Oom.fuse_cancel _ _ _ _ _ _ q14 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q250 := Oom.fuse_cancel _ _ _ _ _ _ q249 q245 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q251 := Oom.fuse_both _ _ _ _ _ _ q250 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                        have q252 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q245 (Oom.dot (Int.ofNat 1) q5 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _
                                                                          (@Eq.refl ℕ (2 ^ c.R)))
                                                                        have q253 := Oom.fuse_pos _ _ _ _ _ _ q251 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q252
                                                                        have q254 := Oom.fuse_neg _ _ _ _ _ _ q248 rfl rfl rfl false false q253
                                                                        have q255 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.r) (Oom.dot
                                                                          (Int.ofNat 1) q245 Oom.dotZ)))) _ q243 q254
                                                                        have q256 := Oom.fuse_cancel _ _ _ _ _ _ q249 (Oom.L c.r) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q257 := Oom.fuse_both _ _ _ _ _ _ q256 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                        have q258 := Oom.fuse_pos _ _ _ _ _ _ q257 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q255)
                                                                        have q259 := Oom.fuse_neg _ _ _ _ _ _ q242 rfl rfl rfl false false q258
                                                                        have q260 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000) (Int.ofNat 1000000000000000000000000000000000000000000000000000000001)
                                                                        have q261 := Oom.fuse_cancel _ _ _ _ _ _ q260 q5 (Int.negSucc 999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q262 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000)
                                                                        have q263 := Oom.fuse_both _ _ _ _ _ _ q261 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q262
                                                                        have q264 := Oom.fuse_pos _ _ _ _ _ _ q263 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q155
                                                                        have q265 := Oom.fuse_right _ _ _ _ _ _ q2 q5 (Int.ofNat 1000) (Int.negSucc 999) rfl
                                                                        have q266 := Oom.fuse_cancel _ _ _ _ _ _ q265 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q267 := Oom.fuse_both _ _ _ _ _ _ q266 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                        have q268 := Oom.fuse_neg _ _ _ _ _ _ q267 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q264
                                                                        have q269 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q21 (Oom.dot (Int.ofNat 1000) (Oom.L c.r) Oom.dotZ))))
                                                                          (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q21 Oom.dotZ))) _ q237 q259 q268
                                                                        have q270 := Oom.fuse_pos _ _ _ _ _ _ q35 rfl rfl rfl true _ q236 (Oom.FM.Forward.toHolds _ _ q269)
                                                                        have q271 := Oom.fuse_neg _ _ _ _ _ _ q29 rfl rfl rfl false false q270
                                                                        have q272 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000001000) (Int.ofNat 1)
                                                                        have q273 := Oom.fuse_left _ _ _ _ _ _ q272 q3 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q274 := Oom.fuse_cancel _ _ _ _ _ _ q273 q5 (Int.negSucc 104000000000000000000000000000000000999) (Int.ofNat 1) rfl
                                                                        have q275 := Oom.fuse_both _ _ _ _ _ _ q274 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                          (Int.negSucc 104000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000) rfl
                                                                        have q276 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000001000000000000000000000000000000000000000000000000000000001)
                                                                        have q277 := Oom.fuse_cancel _ _ _ _ _ _ q276 q3 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q278 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000)
                                                                        have q279 := Oom.fuse_both _ _ _ _ _ _ q277 Oom.dotU (Int.negSucc 104000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000)
                                                                          (Int.ofNat 0) (Int.negSucc 0) q278
                                                                        have q280 := Oom.fuse_pos _ _ _ _ _ _ q279 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q220
                                                                        have q281 := Oom.fuse_pos _ _ _ _ _ _ q275 rfl rfl rfl true _ q280 q155
                                                                        have q282 := Oom.fuse_both _ _ _ _ _ _ q209 q5 (Int.negSucc 999) (Int.negSucc 999999999999999999999999999999999999)
                                                                          (Int.negSucc 104000000000000000000000000000000000999) rfl
                                                                        have q283 := Oom.fuse_cancel _ _ _ _ _ _ q282 q7 (Int.negSucc 103) (Int.ofNat 1) rfl
                                                                        have q284 := Oom.fuse_both _ _ _ _ _ _ q283 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                        have q285 := Oom.fuse_pos _ _ _ _ _ _ q284 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q281 q199
                                                                        have q286 := Oom.fuse_cancel _ _ _ _ _ _ q8 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q287 := Oom.fuse_both _ _ _ _ _ _ q286 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                        have q288 := Oom.fuse_neg _ _ _ _ _ _ q287 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q285
                                                                        have q289 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q25 q271 q288)
                                                                        have q290 := Oom.fuse_pos _ _ _ _ _ _ q19 rfl rfl rfl true _ Oom.miss_zero q289
                                                                        have q291 := Oom.fuse_neg _ _ _ _ _ _ q13 rfl rfl rfl false false q290
                                                                        have q292 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999999999999999999000)
                                                                        have q293 := Oom.fuse_cancel _ _ _ _ _ _ q292 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q294 := Oom.fuse_both _ _ _ _ _ _ q293 q5 (Int.ofNat 1000) (Int.negSucc 999999999999999999999) (Int.negSucc 0) rfl
                                                                        have q295 := Oom.fuse_cancel _ _ _ _ _ _ q294 q7 (Int.ofNat 104) (Int.negSucc 103) rfl
                                                                        have q296 := Oom.fuse_cancel _ _ _ _ _ _ q295 (Oom.L (book₁ f)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q297 := Oom.fuse_both _ _ _ _ _ _ q296 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                        have q298 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                        have q299 := Oom.fuse_cancel _ _ _ _ _ _ q298 q5 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q300 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                        have q301 := Oom.fuse_both _ _ _ _ _ _ q299 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q300
                                                                        have q302 := Oom.fuse_pos _ _ _ _ _ _ q301 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q155
                                                                        have q306 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q307 := Oom.fuse_right _ _ _ _ _ _ q306 q5 (Int.negSucc 999999999999999999999) (Int.ofNat 1000000000000000000000) rfl
                                                                        have q308 := Oom.fuse_right _ _ _ _ _ _ q307 q7 (Int.negSucc 103) (Int.ofNat 104) rfl
                                                                        have q309 := Oom.fuse_left _ _ _ _ _ _ q308 (Oom.L (book₂ f)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                        have q310 := Oom.fuse_cancel _ _ _ _ _ _ q309 (Oom.L (book₁ f)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q311 := Oom.fuse_both _ _ _ _ _ _ q310 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                        have q312 := Oom.fuse_cancel _ _ _ _ _ _ q14 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q313 := Oom.fuse_cancel _ _ _ _ _ _ q312 q5 (Int.ofNat 1000000000000000000000) (Int.negSucc 999999999999999999999) rfl
                                                                        have q314 := Oom.fuse_cancel _ _ _ _ _ _ q313 q7 (Int.ofNat 104) (Int.negSucc 103) rfl
                                                                        have q315 := Oom.fuse_cancel _ _ _ _ _ _ q314 (Oom.L (book₂ f)) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q316 := Oom.fuse_both _ _ _ _ _ _ q315 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                        let q318 := c.S ^ shield 1000
                                                                        let q319 := Oom.L (f.w * q318)
                                                                        have q321 := fun (q317 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (book₂ f)) (Oom.dot (Int.negSucc 0) q319 Oom.dotZ)))) =>
                                                                          Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q319 _ _ _ rfl) q317)
                                                                        let q323 := Oom.L q318
                                                                        have q327 := fun (q322 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q319 (Oom.dot (Int.negSucc 0) q323 (Oom.dot
                                                                          (Int.negSucc 0) q22 Oom.dotZ))))) (q324 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q22 Oom.dotZ))) (q325 : Oom.Miss false (Oom.dot
                                                                          (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q323 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q319 _ _ _
                                                                          (@Oom.Order.step _ _ q22 q323 _ _ rfl) rfl) q322) q324 q325
                                                                        have q328 := Oom.fuse_left _ _ _ _ _ _ q308 q22 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q329 := Oom.fuse_left _ _ _ _ _ _ q328 q323 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                        have q330 := Oom.fuse_cancel _ _ _ _ _ _ q329 q319 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q331 := Oom.fuse_both _ _ _ _ _ _ q330 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q332 := Oom.fuse_left _ _ _ _ _ _ q14 q3 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q333 := Oom.fuse_cancel _ _ _ _ _ _ q332 q5 (Int.ofNat 1000000000000000000000) (Int.negSucc 999999999999999999999) rfl
                                                                        have q334 := Oom.fuse_left _ _ _ _ _ _ q333 q7 (Int.ofNat 104) (Int.ofNat 104) rfl
                                                                        have q335 := Oom.fuse_left _ _ _ _ _ _ q334 q22 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                        have q336 := Oom.fuse_cancel _ _ _ _ _ _ q335 q323 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q337 := Oom.fuse_both _ _ _ _ _ _ q336 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                        have q340 := fun (q338 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q22 q46))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _
                                                                          (@Focus.w_eq c f))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q38 q22 _ q46 rfl) q338)
                                                                        have q341 := Oom.fuse_right _ _ _ _ _ _ q306 q7 (Int.negSucc 103) (Int.ofNat 104) rfl
                                                                        have q342 := Oom.fuse_left _ _ _ _ _ _ q341 q38 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q343 := Oom.fuse_cancel _ _ _ _ _ _ q342 q22 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q344 := Oom.fuse_both _ _ _ _ _ _ q343 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q349 := fun (q345 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q38 (Oom.dot (Int.negSucc 0) q43 (Oom.dot
                                                                          (Int.negSucc 0) q44 Oom.dotZ))))) (q346 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q44 Oom.dotZ))) (q347 : Oom.Miss false q205) =>
                                                                          Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q38 _ _ _ (@Oom.Order.step _ _ q44 q43 _ _ rfl) rfl) q345) q346 q347
                                                                        have q350 := Oom.fuse_left _ _ _ _ _ _ q341 q44 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q351 := Oom.fuse_left _ _ _ _ _ _ q350 q43 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                        have q352 := Oom.fuse_cancel _ _ _ _ _ _ q351 q38 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q353 := Oom.fuse_both _ _ _ _ _ _ q352 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q354 := Oom.fuse_cancel _ _ _ _ _ _ q332 q7 (Int.ofNat 104) (Int.negSucc 103) rfl
                                                                        have q355 := Oom.fuse_left _ _ _ _ _ _ q354 q44 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q356 := Oom.fuse_cancel _ _ _ _ _ _ q355 q43 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q357 := Oom.fuse_both _ _ _ _ _ _ q356 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q359 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.binary c f))
                                                                        have q361 := fun (q358 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q44 (Oom.dot (Int.negSucc 0) q58 Oom.dotZ)))) =>
                                                                          Oom.Laws.L_leRow _ _ q359 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q58 q44 _ _ rfl) q358)
                                                                        have q362 := Oom.fuse_left _ _ _ _ _ _ q306 q58 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q363 := Oom.fuse_cancel _ _ _ _ _ _ q362 q44 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q364 := Oom.fuse_both _ _ _ _ _ _ q363 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q365 := Oom.fuse_cancel _ _ _ _ _ _ q312 q58 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q366 := Oom.fuse_both _ _ _ _ _ _ q365 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                        have q367 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ f.bits))
                                                                        let q368 := Oom.dot (Int.negSucc 0) q3 Oom.dotZ
                                                                        have q369 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q58 q368)) q367
                                                                        have q370 := Oom.fuse_pos _ _ _ _ _ _ q366 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q369
                                                                        have q371 := Oom.fuse_neg _ _ _ _ _ _ q364 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q370
                                                                        have q372 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q361 q371)
                                                                        have q373 := Oom.fuse_cancel _ _ _ _ _ _ q312 q44 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q374 := Oom.fuse_both _ _ _ _ _ _ q373 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                        have q375 := Oom.fuse_pos _ _ _ _ _ _ q374 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q372
                                                                        have q376 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q37) _ (shield_eq 104) (@Eq.refl Bool true)
                                                                        have q377 := Oom.fuse_right _ _ _ _ _ _ q73 q7 (Int.negSucc 103) (Int.ofNat 1) rfl
                                                                        have q378 := Oom.fuse_left _ _ _ _ _ _ q377 q75 (Int.negSucc 103) (Int.negSucc 0) rfl
                                                                        have q379 := Oom.fuse_cancel _ _ _ _ _ _ q378 q43 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q380 := Oom.fuse_both _ _ _ _ _ _ q379 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q383 := fun (q381 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q75 (Oom.dot (Int.negSucc 0) q81 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                                          (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q81 q75 _ _ rfl) q381)
                                                                        have q384 := Oom.fuse_right _ _ _ _ _ _ q2 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q385 := Oom.fuse_left _ _ _ _ _ _ q384 q81 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q386 := Oom.fuse_cancel _ _ _ _ _ _ q385 q75 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q387 := Oom.fuse_both _ _ _ _ _ _ q386 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q388 := Oom.fuse_cancel _ _ _ _ _ _ q14 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q389 := Oom.fuse_cancel _ _ _ _ _ _ q388 q81 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q390 := Oom.fuse_both _ _ _ _ _ _ q389 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                        have q391 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q81 (Oom.dot (Int.negSucc 0) q7 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _
                                                                          (@Eq.refl ℕ (2 ^ c.S)))
                                                                        have q392 := Oom.fuse_pos _ _ _ _ _ _ q390 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q391
                                                                        have q393 := Oom.fuse_neg _ _ _ _ _ _ q387 rfl rfl rfl false false q392
                                                                        have q394 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q383 q393)
                                                                        have q395 := Oom.fuse_cancel _ _ _ _ _ _ q388 q75 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q396 := Oom.fuse_both _ _ _ _ _ _ q395 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                        have q397 := Oom.fuse_pos _ _ _ _ _ _ q396 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q394
                                                                        have q398 := Oom.fuse_neg _ _ _ _ _ _ q380 rfl rfl rfl false false q397
                                                                        have q399 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q43 (Oom.dot (Int.negSucc 103) q75 Oom.dotZ)))) _ q376 q398
                                                                        have q400 := Oom.fuse_pos _ _ _ _ _ _ q357 rfl rfl rfl true _ q375 (Oom.FM.Forward.toHolds _ _ q399)
                                                                        have q401 := Oom.fuse_neg _ _ _ _ _ _ q353 rfl rfl rfl false false q400
                                                                        have q402 := Oom.fuse_right _ _ _ _ _ _ q14 q3 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q403 := Oom.fuse_cancel _ _ _ _ _ _ q402 q44 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q404 := Oom.fuse_both _ _ _ _ _ _ q403 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                        have q405 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                        have q406 := Oom.fuse_pos _ _ _ _ _ _ q405 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q220
                                                                        have q407 := Oom.fuse_pos _ _ _ _ _ _ q404 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q406 q372
                                                                        let q408 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q38 (Oom.dot (Int.negSucc 103) q7 q368))
                                                                        have q409 := Oom.FM.Forward.constImp (Oom.Miss false q408) _ q407
                                                                        have q410 := Oom.fuse_right _ _ _ _ _ _ q14 q7 (Int.negSucc 103) (Int.negSucc 103) rfl
                                                                        have q411 := Oom.fuse_cancel _ _ _ _ _ _ q410 q43 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q412 := Oom.fuse_both _ _ _ _ _ _ q411 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                        have q413 := Oom.fuse_pos _ _ _ _ _ _ q159 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q155
                                                                        have q414 := Oom.fuse_pos _ _ _ _ _ _ q99 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q413 q199
                                                                        have q415 := Oom.fuse_pos _ _ _ _ _ _ q412 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q414 (Oom.FM.Forward.toHolds _ _ q399)
                                                                        have q416 := Oom.FM.Forward.constImp (Oom.Miss false q408) _ q415
                                                                        have q417 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q349 q401 q409 q416)
                                                                        have q418 := Oom.fuse_cancel _ _ _ _ _ _ q312 q7 (Int.ofNat 104) (Int.negSucc 103) rfl
                                                                        have q419 := Oom.fuse_cancel _ _ _ _ _ _ q418 q38 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q420 := Oom.fuse_both _ _ _ _ _ _ q419 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q421 := Oom.fuse_pos _ _ _ _ _ _ q420 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q417
                                                                        have q422 := Oom.fuse_neg _ _ _ _ _ _ q344 rfl rfl rfl false false q421
                                                                        have q423 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q340 q422)
                                                                        have q424 := Oom.fuse_cancel _ _ _ _ _ _ q418 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q425 := Oom.fuse_both _ _ _ _ _ _ q424 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q426 := Oom.fuse_pos _ _ _ _ _ _ q425 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q423
                                                                        have q427 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q318) _ (shield_eq 1000) (@Eq.refl Bool true)
                                                                        have q428 := Oom.fuse_right _ _ _ _ _ _ q238 q5 (Int.negSucc 999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                        have q429 := Oom.fuse_left _ _ _ _ _ _ q428 (Oom.L c.S) (Int.negSucc 999) (Int.negSucc 0) rfl
                                                                        have q430 := Oom.fuse_cancel _ _ _ _ _ _ q429 q323 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q431 := Oom.fuse_both _ _ _ _ _ _ q430 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        let q433 := Oom.L (2 ^ c.dS)
                                                                        have q435 := fun (q432 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.S) (Oom.dot (Int.negSucc 0) q433 Oom.dotZ)))) =>
                                                                          Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.S_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q433 _ _ _ rfl) q432)
                                                                        have q436 := Oom.fuse_left _ _ _ _ _ _ q178 q170 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q437 := Oom.fuse_cancel _ _ _ _ _ _ q436 q433 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q438 := Oom.fuse_both _ _ _ _ _ _ q437 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q439 := Oom.fuse_neg _ _ _ _ _ _ q438 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q191
                                                                        have q440 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q433 (Oom.dot (Int.negSucc 0) q170 Oom.dotZ)))) _
                                                                          (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dS))) q439
                                                                        have q441 := Oom.fuse_cancel _ _ _ _ _ _ q182 q433 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q442 := Oom.fuse_both _ _ _ _ _ _ q441 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q443 := Oom.fuse_pos _ _ _ _ _ _ q442 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q440)
                                                                        have q444 := Oom.fuse_left _ _ _ _ _ _ q178 q433 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q445 := Oom.fuse_cancel _ _ _ _ _ _ q444 (Oom.L c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q446 := Oom.fuse_both _ _ _ _ _ _ q445 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q447 := Oom.fuse_neg _ _ _ _ _ _ q446 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q443
                                                                        have q448 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q435 q447)
                                                                        have q449 := Oom.fuse_cancel _ _ _ _ _ _ q182 (Oom.L c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q450 := Oom.fuse_both _ _ _ _ _ _ q449 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q451 := Oom.fuse_pos _ _ _ _ _ _ q450 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q448
                                                                        have q452 := Oom.fuse_neg _ _ _ _ _ _ q431 rfl rfl rfl false false q451
                                                                        have q453 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q323 (Oom.dot (Int.negSucc 999)
                                                                          (Oom.L c.S) Oom.dotZ)))) _ q427 q452
                                                                        have q454 := Oom.fuse_pos _ _ _ _ _ _ q337 rfl rfl rfl true _ q426 (Oom.FM.Forward.toHolds _ _ q453)
                                                                        have q455 := Oom.fuse_neg _ _ _ _ _ _ q331 rfl rfl rfl false false q454
                                                                        have q456 := Oom.fuse_right _ _ _ _ _ _ q402 q7 (Int.negSucc 103) (Int.negSucc 103) rfl
                                                                        have q457 := Oom.fuse_cancel _ _ _ _ _ _ q456 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q458 := Oom.fuse_both _ _ _ _ _ _ q457 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                        have q459 := Oom.fuse_pos _ _ _ _ _ _ q219 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q220
                                                                        have q460 := Oom.fuse_pos _ _ _ _ _ _ q216 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q459 q155
                                                                        have q461 := Oom.fuse_pos _ _ _ _ _ _ q212 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q460 q199
                                                                        have q462 := Oom.fuse_pos _ _ _ _ _ _ q458 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q461 q423
                                                                        let q463 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q319 (Oom.dot (Int.negSucc 103) q7 (Oom.dot (Int.negSucc 999999999999999999999) q5 q368)))
                                                                        have q464 := Oom.FM.Forward.constImp (Oom.Miss false q463) _ q462
                                                                        have q465 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                        have q466 := Oom.fuse_cancel _ _ _ _ _ _ q465 q5 (Int.negSucc 999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q467 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                        have q468 := Oom.fuse_both _ _ _ _ _ _ q466 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q467
                                                                        have q469 := Oom.fuse_pos _ _ _ _ _ _ q468 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q155
                                                                        have q470 := Oom.fuse_right _ _ _ _ _ _ q14 q5 (Int.negSucc 999999999999999999999) (Int.negSucc 999999999999999999999) rfl
                                                                        have q471 := Oom.fuse_cancel _ _ _ _ _ _ q470 q323 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q472 := Oom.fuse_both _ _ _ _ _ _ q471 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                        have q473 := Oom.fuse_pos _ _ _ _ _ _ q472 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q469 (Oom.FM.Forward.toHolds _ _ q453)
                                                                        have q474 := Oom.FM.Forward.constImp (Oom.Miss false q463) _ q473
                                                                        have q475 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q327 q455 q464 q474)
                                                                        have q476 := Oom.fuse_cancel _ _ _ _ _ _ q314 q319 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q477 := Oom.fuse_both _ _ _ _ _ _ q476 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q478 := Oom.fuse_pos _ _ _ _ _ _ q477 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q475
                                                                        have q479 := Oom.fuse_left _ _ _ _ _ _ q308 q319 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q480 := Oom.fuse_cancel _ _ _ _ _ _ q479 (Oom.L (book₂ f)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q481 := Oom.fuse_both _ _ _ _ _ _ q480 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q482 := Oom.fuse_neg _ _ _ _ _ _ q481 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q478
                                                                        have q483 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q321 q482)
                                                                        have q484 := Oom.fuse_pos _ _ _ _ _ _ q316 rfl rfl rfl true _ Oom.miss_zero q483
                                                                        have q485 := Oom.fuse_neg _ _ _ _ _ _ q311 rfl rfl rfl true true q484
                                                                        have q489 := fun (q1 : Nat.lt (book₂ f) (book₁ f)) => have q305 := (fun (q303 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (book₁ f))
                                                                          (Oom.dot (Int.negSucc 0) (Oom.L (book₂ f)) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q303) :);
                                                                          have q486 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q305 q485) :); have q487 := (Oom.fuse_pos _ _ _ _ _ _ q297 rfl rfl rfl false _ q302 q486 :);
                                                                          (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (book₁ f)) (Oom.dot (Int.ofNat 1) q10 Oom.dotZ)))) _
                                                                             (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q291 q487 :)
                                                                        exact Nat.le_of_not_gt q489)))

def credit :=
  g.F.credit * (2 * g.cap₁ f + g.F.m * (2 * (g.cap₂ f : ℝ)))

lemma system_credit :
    f.b * g.credit f = 2 * (g.layout.M : ℝ) * c.k * g.layout.capacity f := by
  rw [g.capacity]
  simp only [credit, Euc.Frame.credit, layout]
  push_cast
  ring

set_option maxHeartbeats 4000000 in
private lemma rounding : g.excess f * g.rate₂ ≤ f.w := by
  have margin : margin c.M ≤ 1 := by
    unfold Box.margin
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (by norm_cast; (set_option backward.isDefEq.respectTransparency false in
                      have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 10000000000000000000001)
                      have q3 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                      have q4 := Oom.fuse_both _ _ _ _ _ _ q3 Oom.dotU (Int.ofNat 0) (Int.negSucc 10000000000000000000000) (Int.negSucc 0) rfl
                      let q6 := Oom.L (4 * radixD c.M)
                      have q9 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                      have q10 := Oom.fuse_left _ _ _ _ _ _ q9 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                      have q11 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                      have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.ofNat 0) (Int.negSucc 10000000000000000000000) (Int.ofNat 10000000000000000000001) (@Eq.refl ℤ (Int.ofNat 10000000000000000000001))
                      let q14 := Oom.L (radixD c.M)
                      have q18 := fun (q13 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) q14 (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ))))) (q15 : Oom.Miss false (Oom.dot
                        (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ))) (q16 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q14 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q6 _ _ _ (@Oom.Order.step _ _ _ q14 _ _ rfl) rfl) q13) q15 q16
                      have q19 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.L 4) (Int.negSucc 0) (Int.negSucc 0) rfl
                      have q20 := Oom.fuse_left _ _ _ _ _ _ q19 q14 (Int.negSucc 0) (Int.negSucc 0) rfl
                      have q21 := Oom.fuse_cancel _ _ _ _ _ _ q20 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                      have q22 := Oom.fuse_both _ _ _ _ _ _ q21 Oom.dotU (Int.ofNat 0) (Int.negSucc 10000000000000000000000) (Int.ofNat 10000000000000000000001) (@Eq.refl ℤ (Int.ofNat 10000000000000000000001))
                      have q23 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                      have q24 := Oom.fuse_left _ _ _ _ _ _ q23 (Oom.L 4) (Int.negSucc 0) (Int.negSucc 0) rfl
                      have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                      have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 10000000000000000000001) (Int.negSucc 9999999999999999999998) (Int.ofNat 2) rfl
                      let q28 := shield 10000 * c.M
                      let q29 := q28 - 1
                      let q30 := Oom.L (2 ^ q29)
                      have q32 := fun (q27 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q14 (Oom.dot (Int.negSucc 0) q30 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _
                        (@Oom.Order.step _ _ q30 q14 _ _ rfl) q27)
                      let q34 := Oom.V q29
                      let q35 := Oom.V q28
                      have q37 := fun (q33 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q34 (Oom.dot (Int.ofNat 1) (Oom.V 1) (Oom.dot (Int.negSucc 0) q35 Oom.dotZ))))) => Oom.Laws.V_sub_lo _ _ _ rfl
                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q34 _ _ _ (@Oom.Order.step _ _ q35 _ _ _ rfl) rfl) q33)
                      have q38 := Oom.fuse_left _ _ _ _ _ _ q9 q35 (Int.negSucc 0) (Int.negSucc 0) rfl
                      have q39 := Oom.fuse_left _ _ _ _ _ _ q38 (Oom.V 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                      have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 q34 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                      have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.negSucc 9999999999999999999998) (Int.ofNat 9999999999999999999999) (@Eq.refl ℤ (Int.ofNat 9999999999999999999999))
                      have q42 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ q28) _ (shield_eq 10000)
                      have q43 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                      have q44 := Oom.fuse_left _ _ _ _ _ _ q43 (Oom.V c.M) (Int.negSucc 9999) (Int.negSucc 0) rfl
                      have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 q35 (Int.ofNat 1) (Int.ofNat 1) rfl
                      have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 0) (Int.negSucc 9999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                      have q47 := Oom.fuse_cancel _ _ _ _ _ _ q23 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                      have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                      have q51 := fun (q49 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q49)
                      have q52 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                      have q53 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q52)
                      have q54 := Oom.fuse_cancel _ _ _ _ _ _ q23 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                      have q55 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                      have q56 := Oom.fuse_pos _ _ _ _ _ _ q55 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q53
                      have q57 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                      have q58 := Oom.fuse_cancel _ _ _ _ _ _ q57 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                      have q59 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                      have q60 := Oom.fuse_neg _ _ _ _ _ _ q59 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q56
                      have q61 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q51 q60)
                      have q62 := Oom.fuse_pos _ _ _ _ _ _ q48 rfl rfl rfl true _ Oom.miss_zero q61
                      have q63 := Oom.fuse_neg _ _ _ _ _ _ q46 rfl rfl rfl false false q62
                      have q64 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q35 (Oom.dot (Int.negSucc 9999) (Oom.V c.M) Oom.dotZ)))) _ q42 q63
                      have q65 := Oom.fuse_cancel _ _ _ _ _ _ q23 q35 (Int.negSucc 0) (Int.ofNat 1) rfl
                      have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 10000000000000000000000) (Int.negSucc 9999999999999999999999) (Int.ofNat 0) rfl
                      have q67 := Oom.fuse_pos _ _ _ _ _ _ q66 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q64)
                      have q68 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 1) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 1)))
                      have q69 := Oom.fuse_left _ _ _ _ _ _ q23 q35 (Int.negSucc 0) (Int.negSucc 0) rfl
                      have q70 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.V 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                      have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 9999999999999999999999) (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (@Eq.refl ℤ (Int.ofNat 10000000000000000000000))
                      have q72 := Oom.fuse_pos _ _ _ _ _ _ q71 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q67 q68
                      have q73 := Oom.fuse_neg _ _ _ _ _ _ q41 rfl rfl rfl false false q72
                      have q74 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q37 q73)
                      have q75 := Oom.fuse_cancel _ _ _ _ _ _ q23 q34 (Int.negSucc 0) (Int.ofNat 1) rfl
                      have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.ofNat 9999999999999999999999) (Int.negSucc 9999999999999999999998) (Int.ofNat 0) rfl
                      have q77 := Oom.fuse_pos _ _ _ _ _ _ q76 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q74
                      have q78 := Oom.fuse_left _ _ _ _ _ _ q9 q34 (Int.negSucc 0) (Int.negSucc 0) rfl
                      have q79 := Oom.fuse_cancel _ _ _ _ _ _ q78 q30 (Int.ofNat 1) (Int.ofNat 1) rfl
                      have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.ofNat 0) (Int.negSucc 9999999999999999999998) (Int.ofNat 9999999999999999999999) (@Eq.refl ℤ (Int.ofNat 9999999999999999999999))
                      have q81 := Oom.fuse_neg _ _ _ _ _ _ q80 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q77
                      have q82 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q30 (Oom.dot (Int.negSucc 0) q34 Oom.dotZ)))) _ (@Oom.Laws.L_powTwo_lo q29 _ rfl) q81
                      have q83 := Oom.fuse_cancel _ _ _ _ _ _ q23 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
                      have q84 := Oom.fuse_both _ _ _ _ _ _ q83 Oom.dotU (Int.ofNat 9999999999999999999999) (Int.negSucc 9999999999999999999998) (Int.ofNat 0) rfl
                      have q85 := Oom.fuse_pos _ _ _ _ _ _ q84 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q82)
                      have q86 := Oom.fuse_left _ _ _ _ _ _ q9 q30 (Int.negSucc 0) (Int.negSucc 0) rfl
                      have q87 := Oom.fuse_cancel _ _ _ _ _ _ q86 q14 (Int.ofNat 1) (Int.ofNat 1) rfl
                      have q88 := Oom.fuse_both _ _ _ _ _ _ q87 Oom.dotU (Int.ofNat 0) (Int.negSucc 9999999999999999999998) (Int.ofNat 9999999999999999999999) (@Eq.refl ℤ (Int.ofNat 9999999999999999999999))
                      have q89 := Oom.fuse_neg _ _ _ _ _ _ q88 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q85
                      have q90 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q32 q89)
                      have q91 := Oom.fuse_pos _ _ _ _ _ _ q26 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q23 _ _ _ rfl) _ _ _ _ rfl) rfl rfl rfl _ _ Oom.miss_zero
                        (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 4 rfl 2 rfl))) q90
                      have q92 := Oom.fuse_neg _ _ _ _ _ _ q22 rfl rfl rfl false false q91
                      have q93 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3)
                      have q94 := Oom.fuse_cancel _ _ _ _ _ _ q93 (Oom.L 4) (Int.negSucc 0) (Int.ofNat 1) rfl
                      have q95 := Oom.fuse_both _ _ _ _ _ _ q94 Oom.dotU (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 0) rfl
                      have q96 := Oom.fuse_pos _ _ _ _ _ _ q95 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 4 rfl 2 (@Eq.refl Bool true)))
                      let q97 := Oom.dot (Int.negSucc 10000000000000000000000) Oom.dotU (Oom.dot (Int.ofNat 1) q6 Oom.dotZ)
                      have q98 := Oom.FM.Forward.constImp (Oom.Miss false q97) _ q96
                      have q99 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 10000000000000000000000)
                      have q100 := Oom.fuse_cancel _ _ _ _ _ _ q99 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                      have q101 := Oom.fuse_both _ _ _ _ _ _ q100 Oom.dotU (Int.negSucc 0) (Int.negSucc 9999999999999999999998) (Int.negSucc 0) rfl
                      have q102 := Oom.fuse_pos _ _ _ _ _ _ q101 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q90
                      have q103 := Oom.FM.Forward.constImp (Oom.Miss false q97) _ q102
                      have q104 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q18 q92 q98 q103)
                      have q105 := Oom.fuse_cancel _ _ _ _ _ _ q23 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                      have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 10000000000000000000001) (Int.negSucc 10000000000000000000000) (Int.ofNat 0) rfl
                      have q107 := Oom.fuse_pos _ _ _ _ _ _ q106 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q104
                      have q108 := Oom.fuse_neg _ _ _ _ _ _ q12 rfl rfl rfl true true q107
                      have q111 := fun (q1 : Nat.lt (4 * radixD c.M) 1) => have q8 := (fun (q5 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) (Oom.dot (Int.negSucc 0) q6 Oom.dotZ)))) => And.left
                        (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q6 _ _ _ rfl) q5) :); have q109 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q8 q108) :);
                        have q110 := (Oom.fuse_pos _ _ _ _ _ _ q4 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q109 :); (Oom.Laws.L_num_up 1 1 rfl 0 rfl q110 :)
                      exact Nat.le_of_not_gt q111)) |>.trans (by norm_num)
  unfold rate₂
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_right margin _) (by positivity))
  unfold Euc.Frame.credit
  norm_cast
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := g.toBase
   let q3 := q2.F
   let q4 := q3.m
   let q5 := q3.M
   let q6 := 2 * q5
   let q7 := c.k * q6
   let q8 := 2 * q7
   let q9 := q4 * q8
   let q10 := q3.h * q9
   let q11 := q3.L
   let q12 := c.k * q11
   let q13 := q10 + q12
   let q14 := q13 + 1
   let q15 := excess g f * q14
   let q17 := Oom.L q15
   let q18 := Oom.L q14
   let q19 := Oom.L (excess g f)
   have q22 := fun (q16 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q17 (Oom.dot (Int.ofNat 1) q18 (Oom.dot (Int.ofNat 1) q19 Oom.dotZ))))) (q20 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q17 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q15)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q17 _ _ _ (@Oom.Order.step _ _ q19 q18 _ _ rfl) rfl) q16) q20
   have q23 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   let q24 := Oom.V f.bits
   have q25 := Oom.fuse_right _ _ _ _ _ _ q23 q24 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q26 := Oom.V c.S
   have q27 := Oom.fuse_right _ _ _ _ _ _ q25 q26 (Int.ofNat 104) (Int.negSucc 103) rfl
   let q28 := Oom.L q2.P
   have q29 := Oom.fuse_right _ _ _ _ _ _ q27 q28 (Int.negSucc 95) (Int.ofNat 96) rfl
   let q30 := Oom.L c.k
   have q31 := Oom.fuse_right _ _ _ _ _ _ q29 q30 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q32 := Oom.fuse_left _ _ _ _ _ _ q31 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q33 := Oom.fuse_left _ _ _ _ _ _ q32 q18 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) rfl
   have q36 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q37 := Oom.fuse_left _ _ _ _ _ _ q36 q24 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q38 := Oom.fuse_left _ _ _ _ _ _ q37 q26 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q39 := Oom.fuse_both _ _ _ _ _ _ q38 q28 (Int.ofNat 96) (Int.ofNat 3) (Int.ofNat 99) rfl
   have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q41 := Oom.fuse_left _ _ _ _ _ _ q40 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q42 := Oom.fuse_cancel _ _ _ _ _ _ q41 q18 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.negSucc 4) (Int.ofNat 4) (Int.negSucc 0) rfl
   have q44 := Oom.fuse_cancel _ _ _ _ _ _ q36 q24 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 q26 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q46 := Oom.fuse_cancel _ _ _ _ _ _ q45 q28 (Int.ofNat 99) (Int.negSucc 98) rfl
   have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 q19 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q49 := Oom.fuse_right _ _ _ _ _ _ q27 q28 (Int.negSucc 98) (Int.ofNat 99) rfl
   let q50 := q4 * lot g f
   let q51 := Oom.L (2 * q50)
   have q52 := Oom.fuse_left _ _ _ _ _ _ q49 q51 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q53 := Oom.fuse_cancel _ _ _ _ _ _ q52 q19 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q54 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   let q56 := Oom.L q50
   have q59 := fun (q55 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q51 (Oom.dot (Int.ofNat 1) q56 (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ))))) (q57 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q51 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q50 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q51 _ _ _ (@Oom.Order.step _ _ _ q56 _ _ rfl) rfl) q55) q57
   have q60 := Oom.fuse_left _ _ _ _ _ _ q49 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q61 := Oom.fuse_left _ _ _ _ _ _ q60 q56 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q62 := Oom.fuse_cancel _ _ _ _ _ _ q61 q51 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   let q65 := Oom.L (lot g f)
   let q66 := Oom.L q4
   have q69 := fun (q64 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q56 (Oom.dot (Int.ofNat 1) q65 (Oom.dot (Int.ofNat 1) q66 Oom.dotZ))))) (q67 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q56 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q50)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q56 _ _ _ (@Oom.Order.step _ _ q66 q65 _ _ rfl) rfl) q64) q67
   have q70 := Oom.fuse_left _ _ _ _ _ _ q49 q66 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q71 := Oom.fuse_left _ _ _ _ _ _ q70 q65 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q72 := Oom.fuse_cancel _ _ _ _ _ _ q71 q56 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q73 := Oom.fuse_both _ _ _ _ _ _ q72 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q74 := Oom.fuse_both _ _ _ _ _ _ q45 q28 (Int.ofNat 99) (Int.negSucc 99) (Int.negSucc 0) rfl
   have q75 := Oom.fuse_left _ _ _ _ _ _ q74 q66 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q76 := Oom.fuse_cancel _ _ _ _ _ _ q75 q65 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q77 := Oom.fuse_both _ _ _ _ _ _ q76 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q78 := Oom.fuse_cancel _ _ _ _ _ _ q36 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q79 := Oom.fuse_cancel _ _ _ _ _ _ q78 q66 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q81 := Oom.dot (Int.ofNat 1) q28 Oom.dotZ
   have q82 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q66 q81)) (Oom.Laws.L_leRow _ _ (@Base.P_m c.k c.M q2))
   have q83 := Oom.fuse_pos _ _ _ _ _ _ q80 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q82
   have q84 := Oom.fuse_right _ _ _ _ _ _ q27 q28 (Int.negSucc 99) (Int.ofNat 100) rfl
   let q85 := Oom.L (f.w / q2.P ^ shield 100)
   have q86 := Oom.fuse_left _ _ _ _ _ _ q84 q85 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q87 := Oom.fuse_cancel _ _ _ _ _ _ q86 q65 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q88 := Oom.fuse_both _ _ _ _ _ _ q87 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q90 := Oom.L (q2.P ^ shield 100)
   let q91 := Oom.L f.w
   have q94 := fun (q89 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q85 (Oom.dot (Int.negSucc 0) q90 (Oom.dot (Int.ofNat 1) q91 Oom.dotZ))))) (q92 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q85 Oom.dotZ))) => And.left (@Oom.Laws.L_div_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q85 _ _ _ (@Oom.Order.step _ _ q91 q90 _ _ rfl) rfl) q89) q92
   have q95 := Oom.fuse_left _ _ _ _ _ _ q27 q91 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q96 := Oom.fuse_right _ _ _ _ _ _ q95 q28 (Int.negSucc 99) (Int.ofNat 100) (@Eq.refl ℤ (Int.ofNat 100))
   have q97 := Oom.fuse_left _ _ _ _ _ _ q96 q90 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q98 := Oom.fuse_cancel _ _ _ _ _ _ q97 q85 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q99 := Oom.fuse_both _ _ _ _ _ _ q98 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q100 := Oom.fuse_left _ _ _ _ _ _ q38 q91 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q101 := Oom.fuse_cancel _ _ _ _ _ _ q100 q28 (Int.ofNat 100) (Int.negSucc 99) (@Eq.refl ℤ (Int.ofNat 0))
   have q102 := Oom.fuse_cancel _ _ _ _ _ _ q101 q90 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q103 := Oom.fuse_both _ _ _ _ _ _ q102 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q105 := c.s ^ shield 104
   let q106 := Oom.L (f.d * q105)
   let q107 := Oom.L q105
   let q108 := Oom.L f.d
   let q110 := Oom.dot (Int.negSucc 0) q106 Oom.dotZ
   have q112 := fun (q104 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q106 (Oom.dot (Int.ofNat 1) q107 (Oom.dot (Int.ofNat 1) q108 Oom.dotZ))))) (q109 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU q110)) => And.left (@Oom.Laws.L_mulRow_up _ q105 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q106 _ _ _ (@Oom.Order.step _ _ q108 q107 _ _ rfl) rfl) q104) q109
   have q113 := Oom.fuse_left _ _ _ _ _ _ q27 q108 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q114 := Oom.fuse_left _ _ _ _ _ _ q113 q107 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q115 := Oom.fuse_cancel _ _ _ _ _ _ q114 q106 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q116 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q117 := Oom.fuse_cancel _ _ _ _ _ _ q37 q26 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q118 := Oom.fuse_left _ _ _ _ _ _ q117 q108 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q119 := Oom.fuse_cancel _ _ _ _ _ _ q118 q107 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q120 := Oom.fuse_both _ _ _ _ _ _ q119 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q121 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Focus.binary c f))
   let q122 := Oom.L (2 ^ f.bits)
   have q123 := Oom.fuse_left _ _ _ _ _ _ q25 q122 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q124 := Oom.fuse_cancel _ _ _ _ _ _ q123 q108 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q125 := Oom.fuse_both _ _ _ _ _ _ q124 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q126 := Oom.fuse_cancel _ _ _ _ _ _ q44 q122 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q127 := Oom.fuse_both _ _ _ _ _ _ q126 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q128 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ f.bits))
   have q129 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q122 (Oom.dot (Int.ofNat 1) q24 Oom.dotZ))) q128
   have q130 := Oom.fuse_pos _ _ _ _ _ _ q127 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q129
   have q131 := Oom.fuse_neg _ _ _ _ _ _ q125 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q130
   have q132 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q108 (Oom.dot (Int.ofNat 1) q122 Oom.dotZ)))) _ q121 q131
   have q133 := Oom.fuse_cancel _ _ _ _ _ _ q44 q108 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q134 := Oom.fuse_both _ _ _ _ _ _ q133 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q135 := Oom.fuse_pos _ _ _ _ _ _ q134 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q132)
   have q136 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q105) _ (shield_eq 104) (@Eq.refl Bool true)
   have q137 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 104)
   have q138 := Oom.fuse_right _ _ _ _ _ _ q137 q26 (Int.ofNat 104) (Int.negSucc 0) rfl
   let q139 := Oom.L c.s
   have q140 := Oom.fuse_left _ _ _ _ _ _ q138 q139 (Int.ofNat 104) (Int.ofNat 1) rfl
   have q141 := Oom.fuse_cancel _ _ _ _ _ _ q140 q107 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q142 := Oom.fuse_both _ _ _ _ _ _ q141 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q143 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
   have q144 := Oom.fuse_right _ _ _ _ _ _ q23 q26 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q145 := Oom.L (2 ^ c.S)
   have q146 := Oom.fuse_left _ _ _ _ _ _ q144 q145 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q147 := Oom.fuse_cancel _ _ _ _ _ _ q146 q139 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q148 := Oom.fuse_both _ _ _ _ _ _ q147 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q149 := Oom.fuse_cancel _ _ _ _ _ _ q36 q26 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q150 := Oom.fuse_cancel _ _ _ _ _ _ q149 q145 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q151 := Oom.fuse_both _ _ _ _ _ _ q150 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q152 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q145 (Oom.dot (Int.ofNat 1) q26 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S)))
   have q153 := Oom.fuse_pos _ _ _ _ _ _ q151 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q152
   have q154 := Oom.fuse_neg _ _ _ _ _ _ q148 rfl rfl rfl false false q153
   have q155 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q139 (Oom.dot (Int.ofNat 1) q145 Oom.dotZ)))) _ q143 q154
   have q156 := Oom.fuse_cancel _ _ _ _ _ _ q149 q139 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q157 := Oom.fuse_both _ _ _ _ _ _ q156 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q158 := Oom.fuse_pos _ _ _ _ _ _ q157 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q155)
   have q159 := Oom.fuse_neg _ _ _ _ _ _ q142 rfl rfl rfl false false q158
   have q160 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104) (Int.ofNat 1)
   let q161 := Oom.V c.R0
   have q162 := Oom.fuse_right _ _ _ _ _ _ q160 q161 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
   have q163 := Oom.fuse_cancel _ _ _ _ _ _ q162 q26 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q164 := Oom.fuse_both _ _ _ _ _ _ q163 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q165 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q166 := @Eq.refl ℤ (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999)
   let q167 := Oom.V c.M
   have q168 := Oom.fuse_right _ _ _ _ _ _ q165 q167 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999) q166
   have q169 := Oom.fuse_cancel _ _ _ _ _ _ q168 q161 (Int.negSucc 103999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q170 := Oom.fuse_both _ _ _ _ _ _ q169 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q173 := fun (q171 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q167 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q167 _ _ rfl) q171)
   have q174 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
   have q175 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q174)
   have q176 := Oom.fuse_cancel _ _ _ _ _ _ q36 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q177 := Oom.fuse_both _ _ _ _ _ _ q176 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
   have q178 := Oom.fuse_pos _ _ _ _ _ _ q177 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q175
   have q179 := Oom.fuse_left _ _ _ _ _ _ q23 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q180 := Oom.fuse_cancel _ _ _ _ _ _ q179 q167 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q181 := Oom.fuse_both _ _ _ _ _ _ q180 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
   have q182 := Oom.fuse_neg _ _ _ _ _ _ q181 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q178
   have q183 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q173 q182)
   have q184 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q185 := Oom.fuse_cancel _ _ _ _ _ _ q184 q167 (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q186 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q187 := Oom.fuse_both _ _ _ _ _ _ q185 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q186
   have q188 := Oom.fuse_pos _ _ _ _ _ _ q187 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q183
   let q190 := Oom.V (shield 1000000000000000000 * c.M)
   have q192 := fun (q189 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q161 (Oom.dot (Int.negSucc 0) q190 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q190 q161 _ _ rfl) q189)
   have q193 := Oom.fuse_right _ _ _ _ _ _ q23 q167 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q194 := Oom.fuse_left _ _ _ _ _ _ q193 q190 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q195 := Oom.fuse_cancel _ _ _ _ _ _ q194 q161 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q196 := Oom.fuse_both _ _ _ _ _ _ q195 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q197 := Oom.fuse_cancel _ _ _ _ _ _ q36 q167 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q198 := Oom.fuse_cancel _ _ _ _ _ _ q197 q190 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q200 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q190 (Oom.dot (Int.negSucc 999999999999999999) q167 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000))
   have q201 := Oom.fuse_pos _ _ _ _ _ _ q199 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q200
   have q202 := Oom.fuse_neg _ _ _ _ _ _ q196 rfl rfl rfl false false q201
   have q203 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q192 q202)
   have q204 := Oom.fuse_pos _ _ _ _ _ _ q170 rfl rfl rfl true _ q188 q203
   let q206 := Oom.V (shield 1000000000000000000 * c.dS)
   have q208 := fun (q205 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q26 (Oom.dot (Int.negSucc 0) q206 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q206 q26 _ _ rfl) q205)
   have q209 := Oom.fuse_right _ _ _ _ _ _ q23 q161 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
   have q210 := Oom.fuse_left _ _ _ _ _ _ q209 q206 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q211 := Oom.fuse_cancel _ _ _ _ _ _ q210 q26 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q213 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
   have q214 := Oom.fuse_right _ _ _ _ _ _ q213 q161 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
   have q215 := Oom.fuse_left _ _ _ _ _ _ q214 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
   have q216 := Oom.fuse_cancel _ _ _ _ _ _ q215 q206 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q217 := Oom.fuse_both _ _ _ _ _ _ q216 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q219 := Oom.V (shield 1000000000000000000 * c.R)
   have q221 := fun (q218 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q219 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q219 _ _ _ rfl) q218)
   have q222 := Oom.fuse_right _ _ _ _ _ _ q23 q161 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
   have q223 := Oom.fuse_left _ _ _ _ _ _ q222 q219 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q224 := Oom.fuse_cancel _ _ _ _ _ _ q223 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q225 := Oom.fuse_both _ _ _ _ _ _ q224 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q226 := Oom.fuse_right _ _ _ _ _ _ q213 q161 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q227 := Oom.fuse_left _ _ _ _ _ _ q226 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q228 := Oom.fuse_cancel _ _ _ _ _ _ q227 q219 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q231 := Oom.V (shield 1000000000000000000 * c.R0)
   have q233 := fun (q230 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q231 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q231 _ _ _ rfl) q230)
   have q234 := Oom.fuse_right _ _ _ _ _ _ q23 q161 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q235 := Oom.fuse_left _ _ _ _ _ _ q234 q231 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q236 := Oom.fuse_cancel _ _ _ _ _ _ q235 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q237 := Oom.fuse_both _ _ _ _ _ _ q236 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q238 := Oom.fuse_cancel _ _ _ _ _ _ q36 q161 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q239 := Oom.fuse_cancel _ _ _ _ _ _ q238 q231 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q240 := Oom.fuse_both _ _ _ _ _ _ q239 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q241 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q231 (Oom.dot (Int.negSucc 999999999999999999) q161 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000))
   have q242 := Oom.fuse_pos _ _ _ _ _ _ q240 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q241
   have q243 := Oom.fuse_neg _ _ _ _ _ _ q237 rfl rfl rfl false false q242
   have q244 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q233 q243)
   have q245 := Oom.fuse_cancel _ _ _ _ _ _ q238 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q246 := Oom.fuse_both _ _ _ _ _ _ q245 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q247 := Oom.fuse_pos _ _ _ _ _ _ q246 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q244
   have q248 := Oom.fuse_neg _ _ _ _ _ _ q229 rfl rfl rfl false false q247
   have q249 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q219 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000)) q248
   have q250 := Oom.fuse_cancel _ _ _ _ _ _ q36 q161 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
   have q251 := Oom.fuse_cancel _ _ _ _ _ _ q250 q219 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q252 := Oom.fuse_both _ _ _ _ _ _ q251 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q253 := Oom.fuse_pos _ _ _ _ _ _ q252 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q249)
   have q254 := Oom.fuse_neg _ _ _ _ _ _ q225 rfl rfl rfl false false q253
   have q255 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q221 q254)
   have q256 := Oom.fuse_cancel _ _ _ _ _ _ q250 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q257 := Oom.fuse_both _ _ _ _ _ _ q256 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q258 := Oom.fuse_pos _ _ _ _ _ _ q257 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q255
   have q259 := Oom.fuse_neg _ _ _ _ _ _ q217 rfl rfl rfl false false q258
   have q260 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q206 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000)) q259
   have q261 := Oom.fuse_cancel _ _ _ _ _ _ q36 q161 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
   have q262 := Oom.fuse_cancel _ _ _ _ _ _ q261 q206 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q263 := Oom.fuse_both _ _ _ _ _ _ q262 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q264 := Oom.fuse_pos _ _ _ _ _ _ q263 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q260)
   have q265 := Oom.fuse_neg _ _ _ _ _ _ q212 rfl rfl rfl false false q264
   have q266 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q208 q265)
   have q267 := Oom.fuse_pos _ _ _ _ _ _ q164 rfl rfl rfl true _ q204 q266
   have q268 := Oom.fuse_right _ _ _ _ _ _ q23 q26 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q269 := Oom.fuse_cancel _ _ _ _ _ _ q268 q107 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q270 := Oom.fuse_both _ _ _ _ _ _ q269 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q271 := Oom.fuse_neg _ _ _ _ _ _ q270 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q267
   let q272 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q107 Oom.dotZ)
   have q273 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q107 (Oom.dot (Int.ofNat 104) q139 Oom.dotZ)))) (Oom.Miss false q272) _ q136 q159 q271
   have q274 := Oom.fuse_pos _ _ _ _ _ _ q120 rfl rfl rfl true _ q135 (Oom.FM.Forward.toHolds _ _ q273)
   have q275 := Oom.fuse_neg _ _ _ _ _ _ q116 rfl rfl rfl false false q274
   have q276 := Oom.fuse_left _ _ _ _ _ _ q160 q24 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q277 := Oom.fuse_right _ _ _ _ _ _ q276 q161 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
   have q278 := Oom.fuse_cancel _ _ _ _ _ _ q277 q26 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q279 := Oom.fuse_both _ _ _ _ _ _ q278 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q280 := Oom.fuse_left _ _ _ _ _ _ q165 q24 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q281 := Oom.fuse_right _ _ _ _ _ _ q280 q167 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999) q166
   have q282 := Oom.fuse_cancel _ _ _ _ _ _ q281 q161 (Int.negSucc 103999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q283 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q284 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q285 := Oom.fuse_left _ _ _ _ _ _ q284 q24 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q286 := Oom.fuse_cancel _ _ _ _ _ _ q285 q167 (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q287 := Oom.fuse_both _ _ _ _ _ _ q286 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q186
   have q288 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q289 := Oom.fuse_cancel _ _ _ _ _ _ q288 q24 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q290 := Oom.fuse_both _ _ _ _ _ _ q289 Oom.dotU (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 0) (Int.negSucc 0) q186
   have q291 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor f.bits)
   have q292 := Oom.fuse_pos _ _ _ _ _ _ q290 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q291
   have q293 := Oom.fuse_pos _ _ _ _ _ _ q287 rfl rfl rfl true _ q292 q183
   have q294 := Oom.fuse_pos _ _ _ _ _ _ q283 rfl rfl rfl true _ q293 q203
   have q295 := Oom.fuse_pos _ _ _ _ _ _ q279 rfl rfl rfl true _ q294 q266
   have q296 := Oom.fuse_cancel _ _ _ _ _ _ q27 q106 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q297 := Oom.fuse_both _ _ _ _ _ _ q296 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q298 := Oom.fuse_neg _ _ _ _ _ _ q297 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q295
   have q299 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q112 q275 q298)
   have q300 := Oom.fuse_cancel _ _ _ _ _ _ q45 q106 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q301 := Oom.fuse_both _ _ _ _ _ _ q300 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q302 := Oom.fuse_pos _ _ _ _ _ _ q301 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q299
   have q303 := Oom.fuse_left _ _ _ _ _ _ q27 q106 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q304 := Oom.fuse_cancel _ _ _ _ _ _ q303 q91 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q305 := Oom.fuse_both _ _ _ _ _ _ q304 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q306 := Oom.fuse_neg _ _ _ _ _ _ q305 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q302
   have q307 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q91 (Oom.dot (Int.ofNat 1) q106 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Focus.w_eq c f))) q306
   have q308 := Oom.fuse_cancel _ _ _ _ _ _ q45 q91 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q309 := Oom.fuse_both _ _ _ _ _ _ q308 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q310 := Oom.fuse_pos _ _ _ _ _ _ q309 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q307)
   have q311 := Oom.fuse_pos _ _ _ _ _ _ q103 rfl rfl rfl true _ q310 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_powRow_lo _ _ _ rfl 100 (@shield_eq _) (@Eq.refl Bool true)))
   have q312 := Oom.fuse_neg _ _ _ _ _ _ q99 rfl rfl rfl false false q311
   have q313 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100) (Int.ofNat 1)
   have q314 := Oom.fuse_left _ _ _ _ _ _ q313 q24 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q315 := Oom.fuse_right _ _ _ _ _ _ q314 q161 (Int.ofNat 1) (Int.ofNat 100) rfl
   have q316 := Oom.fuse_left _ _ _ _ _ _ q315 q26 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q317 := Oom.fuse_cancel _ _ _ _ _ _ q316 q28 (Int.ofNat 100) (Int.negSucc 0) rfl
   have q318 := Oom.fuse_both _ _ _ _ _ _ q317 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q319 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 103999999999999999999999999999999999999999999999999999900) (Int.ofNat 1)
   have q320 := Oom.fuse_left _ _ _ _ _ _ q319 q24 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q321 := @Eq.refl ℤ (Int.negSucc 103999999999999999999999999999999999999999999999999999899999999999999999999)
   have q322 := Oom.fuse_right _ _ _ _ _ _ q320 q167 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999899999999999999999999) q321
   have q323 := Oom.fuse_cancel _ _ _ _ _ _ q322 q161 (Int.negSucc 103999999999999999999999999999999999999999999999999999899) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q324 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q325 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 103999999999999999999999999999999999999999999999999999900000000000000000000) (Int.ofNat 1)
   have q326 := Oom.fuse_left _ _ _ _ _ _ q325 q24 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q327 := Oom.fuse_cancel _ _ _ _ _ _ q326 q167 (Int.negSucc 103999999999999999999999999999999999999999999999999999899999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q328 := @Eq.refl ℤ (Int.negSucc 103999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000)
   have q329 := Oom.fuse_both _ _ _ _ _ _ q327 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000) q328
   have q330 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 103999999999999999999999999999999999999999999999999999900000000000000000000000000000000000001)
   have q331 := Oom.fuse_cancel _ _ _ _ _ _ q330 q24 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q332 := Oom.fuse_both _ _ _ _ _ _ q331 Oom.dotU (Int.negSucc 103999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000) (Int.ofNat 0) (Int.negSucc 0) q328
   have q333 := Oom.fuse_pos _ _ _ _ _ _ q332 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q291
   have q334 := Oom.fuse_pos _ _ _ _ _ _ q329 rfl rfl rfl true _ q333 q183
   have q335 := Oom.fuse_pos _ _ _ _ _ _ q324 rfl rfl rfl true _ q334 q203
   have q336 := Oom.fuse_both _ _ _ _ _ _ q276 q161 (Int.ofNat 100) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999899) rfl
   have q337 := Oom.fuse_cancel _ _ _ _ _ _ q336 q26 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q338 := Oom.fuse_both _ _ _ _ _ _ q337 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q339 := Oom.fuse_pos _ _ _ _ _ _ q338 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q335 q266
   have q340 := Oom.fuse_right _ _ _ _ _ _ q23 q161 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q341 := Oom.fuse_left _ _ _ _ _ _ q340 (Oom.L c.r0) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q342 := Oom.fuse_cancel _ _ _ _ _ _ q341 q28 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q343 := Oom.fuse_both _ _ _ _ _ _ q342 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q344 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r0_eq c))
   have q345 := Oom.fuse_cancel _ _ _ _ _ _ q36 q161 (Int.negSucc 0) (Int.ofNat 1) rfl
   let q346 := Oom.L (2 ^ c.R0)
   have q347 := Oom.fuse_cancel _ _ _ _ _ _ q345 q346 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q348 := Oom.fuse_both _ _ _ _ _ _ q347 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q349 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q346 (Oom.dot (Int.ofNat 1) q161 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R0)))
   have q350 := Oom.fuse_pos _ _ _ _ _ _ q348 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q349
   have q351 := Oom.fuse_left _ _ _ _ _ _ q340 q346 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q352 := Oom.fuse_cancel _ _ _ _ _ _ q351 (Oom.L c.r0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q353 := Oom.fuse_both _ _ _ _ _ _ q352 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q354 := Oom.fuse_neg _ _ _ _ _ _ q353 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q350
   have q355 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.r0) (Oom.dot (Int.ofNat 1) q346 Oom.dotZ)))) _ q344 q354
   have q356 := Oom.fuse_cancel _ _ _ _ _ _ q345 (Oom.L c.r0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q357 := Oom.fuse_both _ _ _ _ _ _ q356 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q358 := Oom.fuse_pos _ _ _ _ _ _ q357 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q355)
   have q359 := Oom.fuse_neg _ _ _ _ _ _ q343 rfl rfl rfl false false q358
   have q360 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q28 (Oom.dot (Int.ofNat 1) (Oom.L c.r0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@P_upper c g)) q359
   have q361 := Oom.fuse_pos _ _ _ _ _ _ q318 rfl rfl rfl true _ q339 (Oom.FM.Forward.toHolds _ _ q360)
   have q362 := Oom.fuse_cancel _ _ _ _ _ _ q84 q85 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q363 := Oom.fuse_both _ _ _ _ _ _ q362 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q364 := Oom.fuse_neg _ _ _ _ _ _ q363 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q361
   have q365 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q94 q312 q364)
   have q366 := Oom.fuse_cancel _ _ _ _ _ _ q45 q28 (Int.ofNat 100) (Int.negSucc 99) rfl
   have q367 := Oom.fuse_cancel _ _ _ _ _ _ q366 q85 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q368 := Oom.fuse_both _ _ _ _ _ _ q367 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q369 := Oom.fuse_pos _ _ _ _ _ _ q368 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q365
   have q370 := Oom.fuse_neg _ _ _ _ _ _ q88 rfl rfl rfl false false q369
   have q371 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q65 (Oom.dot (Int.ofNat 1) q85 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q370
   have q372 := Oom.fuse_pos _ _ _ _ _ _ q77 rfl rfl rfl true _ q83 (Oom.FM.Forward.toHolds _ _ q371)
   have q373 := Oom.fuse_neg _ _ _ _ _ _ q73 rfl rfl rfl false false q372
   have q374 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 99) (Int.ofNat 1)
   have q375 := Oom.fuse_left _ _ _ _ _ _ q374 q24 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q376 := Oom.fuse_right _ _ _ _ _ _ q375 q161 (Int.ofNat 1) (Int.ofNat 99) rfl
   have q377 := Oom.fuse_left _ _ _ _ _ _ q376 q26 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q378 := Oom.fuse_cancel _ _ _ _ _ _ q377 q28 (Int.ofNat 99) (Int.negSucc 0) rfl
   have q379 := Oom.fuse_both _ _ _ _ _ _ q378 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q380 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 103999999999999999999999999999999999999999999999999999901) (Int.ofNat 1)
   have q381 := Oom.fuse_left _ _ _ _ _ _ q380 q24 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q382 := @Eq.refl ℤ (Int.negSucc 103999999999999999999999999999999999999999999999999999900999999999999999999)
   have q383 := Oom.fuse_right _ _ _ _ _ _ q381 q167 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999900999999999999999999) q382
   have q384 := Oom.fuse_cancel _ _ _ _ _ _ q383 q161 (Int.negSucc 103999999999999999999999999999999999999999999999999999900) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q385 := Oom.fuse_both _ _ _ _ _ _ q384 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q386 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 103999999999999999999999999999999999999999999999999999901000000000000000000) (Int.ofNat 1)
   have q387 := Oom.fuse_left _ _ _ _ _ _ q386 q24 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q388 := Oom.fuse_cancel _ _ _ _ _ _ q387 q167 (Int.negSucc 103999999999999999999999999999999999999999999999999999900999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q389 := @Eq.refl ℤ (Int.negSucc 103999999999999999999999999999999999999999999999999999901000000000000000000000000000000000000)
   have q390 := Oom.fuse_both _ _ _ _ _ _ q388 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999901000000000000000000000000000000000000) q389
   have q391 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 103999999999999999999999999999999999999999999999999999901000000000000000000000000000000000001)
   have q392 := Oom.fuse_cancel _ _ _ _ _ _ q391 q24 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q393 := Oom.fuse_both _ _ _ _ _ _ q392 Oom.dotU (Int.negSucc 103999999999999999999999999999999999999999999999999999901000000000000000000000000000000000000) (Int.ofNat 0) (Int.negSucc 0) q389
   have q394 := Oom.fuse_pos _ _ _ _ _ _ q393 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q291
   have q395 := Oom.fuse_pos _ _ _ _ _ _ q390 rfl rfl rfl true _ q394 q183
   have q396 := Oom.fuse_pos _ _ _ _ _ _ q385 rfl rfl rfl true _ q395 q203
   have q397 := Oom.fuse_both _ _ _ _ _ _ q276 q161 (Int.ofNat 99) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999900) rfl
   have q398 := Oom.fuse_cancel _ _ _ _ _ _ q397 q26 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q399 := Oom.fuse_both _ _ _ _ _ _ q398 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q400 := Oom.fuse_pos _ _ _ _ _ _ q399 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q396 q266
   have q401 := Oom.fuse_pos _ _ _ _ _ _ q379 rfl rfl rfl true _ q400 (Oom.FM.Forward.toHolds _ _ q360)
   have q402 := Oom.fuse_cancel _ _ _ _ _ _ q49 q56 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q403 := Oom.fuse_both _ _ _ _ _ _ q402 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q404 := Oom.fuse_neg _ _ _ _ _ _ q403 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q401
   have q405 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q69 q373 q404)
   have q406 := Oom.fuse_left _ _ _ _ _ _ q46 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q407 := Oom.fuse_cancel _ _ _ _ _ _ q406 q56 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q408 := Oom.fuse_both _ _ _ _ _ _ q407 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q409 := Oom.fuse_cancel _ _ _ _ _ _ q36 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q410 := Oom.fuse_both _ _ _ _ _ _ q409 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q411 := Oom.fuse_pos _ _ _ _ _ _ q410 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))
   have q412 := Oom.fuse_pos _ _ _ _ _ _ q408 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q411 q405
   have q413 := Oom.fuse_neg _ _ _ _ _ _ q63 rfl rfl rfl false false q412
   have q414 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 103999999999999999999999999999999999999999999999999999901000000000000000000000000000000000002)
   have q415 := Oom.fuse_cancel _ _ _ _ _ _ q414 q24 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q416 := @Eq.refl ℤ (Int.negSucc 103999999999999999999999999999999999999999999999999999901000000000000000000000000000000000001)
   have q417 := Oom.fuse_both _ _ _ _ _ _ q415 Oom.dotU (Int.negSucc 103999999999999999999999999999999999999999999999999999901000000000000000000000000000000000001) (Int.ofNat 0) (Int.negSucc 0) q416
   have q418 := Oom.fuse_pos _ _ _ _ _ _ q417 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q291
   have q419 := Oom.fuse_both _ _ _ _ _ _ q388 Oom.dotU (Int.negSucc 1) (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999901000000000000000000000000000000000001) rfl
   have q420 := Oom.fuse_pos _ _ _ _ _ _ q419 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q418 q183
   have q421 := Oom.fuse_both _ _ _ _ _ _ q384 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
   have q422 := Oom.fuse_pos _ _ _ _ _ _ q421 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q420 q203
   have q423 := Oom.fuse_both _ _ _ _ _ _ q398 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
   have q424 := Oom.fuse_pos _ _ _ _ _ _ q423 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q422 q266
   have q425 := Oom.fuse_both _ _ _ _ _ _ q378 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
   have q426 := Oom.fuse_pos _ _ _ _ _ _ q425 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q424 (Oom.FM.Forward.toHolds _ _ q360)
   have q427 := Oom.fuse_cancel _ _ _ _ _ _ q49 q51 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q428 := Oom.fuse_both _ _ _ _ _ _ q427 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q429 := Oom.fuse_neg _ _ _ _ _ _ q428 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q426
   have q430 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q59 q413 q429)
   have q431 := Oom.fuse_cancel _ _ _ _ _ _ q46 q51 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q432 := Oom.fuse_both _ _ _ _ _ _ q431 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q433 := Oom.fuse_pos _ _ _ _ _ _ q432 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q430
   have q434 := Oom.fuse_neg _ _ _ _ _ _ q54 rfl rfl rfl false false q433
   have q435 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q19 (Oom.dot (Int.ofNat 1) q51 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q434
   have q436 := Oom.fuse_pos _ _ _ _ _ _ q48 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q435)
   have q437 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q14))
   have q438 := Oom.fuse_right _ _ _ _ _ _ q23 q28 (Int.ofNat 3) (Int.negSucc 2) rfl
   have q439 := Oom.fuse_right _ _ _ _ _ _ q438 q30 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q440 := Oom.L q13
   have q441 := Oom.fuse_left _ _ _ _ _ _ q439 q440 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q442 := Oom.fuse_cancel _ _ _ _ _ _ q441 q18 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q443 := Oom.fuse_both _ _ _ _ _ _ q442 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) rfl
   have q444 := Oom.fuse_cancel _ _ _ _ _ _ q36 q28 (Int.negSucc 2) (Int.ofNat 3) rfl
   have q445 := Oom.fuse_cancel _ _ _ _ _ _ q444 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q446 := Oom.fuse_cancel _ _ _ _ _ _ q445 q440 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q447 := Oom.fuse_both _ _ _ _ _ _ q446 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q448 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q13))
   let q450 := Oom.L q10
   let q451 := Oom.L q9
   let q452 := Oom.L q3.h
   have q455 := fun (q449 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q450 (Oom.dot (Int.ofNat 1) q451 (Oom.dot (Int.ofNat 1) q452 Oom.dotZ))))) (q453 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q450 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q10)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q450 _ _ _ (@Oom.Order.step _ _ q452 q451 _ _ rfl) rfl) q449) q453
   have q456 := Oom.fuse_left _ _ _ _ _ _ q439 q452 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q457 := Oom.fuse_left _ _ _ _ _ _ q456 q451 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q458 := Oom.fuse_cancel _ _ _ _ _ _ q457 q450 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q459 := Oom.fuse_both _ _ _ _ _ _ q458 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q460 := Oom.fuse_both _ _ _ _ _ _ q36 q28 (Int.negSucc 2) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q461 := Oom.fuse_cancel _ _ _ _ _ _ q460 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q462 := Oom.fuse_left _ _ _ _ _ _ q461 q452 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q463 := Oom.fuse_cancel _ _ _ _ _ _ q462 q451 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q464 := Oom.fuse_both _ _ _ _ _ _ q463 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q465 := Oom.fuse_right _ _ _ _ _ _ q23 q28 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q466 := Oom.L q2.h
   have q467 := Oom.fuse_left _ _ _ _ _ _ q465 q466 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q468 := Oom.fuse_cancel _ _ _ _ _ _ q467 q452 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q469 := Oom.fuse_both _ _ _ _ _ _ q468 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q470 := Oom.fuse_cancel _ _ _ _ _ _ q78 q466 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q471 := Oom.fuse_both _ _ _ _ _ _ q470 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q472 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q466 q81)) (Oom.Laws.L_leRow _ _ (@Base.P_h c.k c.M q2))
   have q473 := Oom.fuse_pos _ _ _ _ _ _ q471 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q472
   have q474 := Oom.fuse_neg _ _ _ _ _ _ q469 rfl rfl rfl false false q473
   have q475 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q452 (Oom.dot (Int.ofNat 1) q466 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@Base.h_le c.k c.M q2)) q474
   have q476 := Oom.fuse_cancel _ _ _ _ _ _ q78 q452 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q477 := Oom.fuse_both _ _ _ _ _ _ q476 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q478 := Oom.fuse_pos _ _ _ _ _ _ q477 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q475)
   let q480 := Oom.L q8
   have q483 := fun (q479 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q451 (Oom.dot (Int.ofNat 1) q480 (Oom.dot (Int.ofNat 1) q66 Oom.dotZ))))) (q481 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q451 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q9)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q451 _ _ _ (@Oom.Order.step _ _ q66 q480 _ _ rfl) rfl) q479) q481
   have q484 := Oom.fuse_right _ _ _ _ _ _ q23 q28 (Int.ofNat 2) (Int.negSucc 1) rfl
   have q485 := Oom.fuse_right _ _ _ _ _ _ q484 q30 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q486 := Oom.fuse_left _ _ _ _ _ _ q485 q66 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q487 := Oom.fuse_left _ _ _ _ _ _ q486 q480 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q488 := Oom.fuse_cancel _ _ _ _ _ _ q487 q451 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q489 := Oom.fuse_both _ _ _ _ _ _ q488 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) rfl
   have q490 := Oom.fuse_both _ _ _ _ _ _ q36 q28 (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q491 := Oom.fuse_cancel _ _ _ _ _ _ q490 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q492 := Oom.fuse_left _ _ _ _ _ _ q491 q66 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q493 := Oom.fuse_cancel _ _ _ _ _ _ q492 q480 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q494 := Oom.fuse_both _ _ _ _ _ _ q493 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   let q496 := Oom.L q7
   have q499 := fun (q495 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q480 (Oom.dot (Int.ofNat 1) q496 (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ))))) (q497 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q480 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q8)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q480 _ _ _ (@Oom.Order.step _ _ _ q496 _ _ rfl) rfl) q495) q497
   have q500 := Oom.fuse_right _ _ _ _ _ _ q465 q30 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q501 := Oom.fuse_left _ _ _ _ _ _ q500 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q502 := Oom.fuse_left _ _ _ _ _ _ q501 q496 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q503 := Oom.fuse_cancel _ _ _ _ _ _ q502 q480 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q504 := Oom.fuse_both _ _ _ _ _ _ q503 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) rfl
   have q505 := Oom.fuse_cancel _ _ _ _ _ _ q78 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q506 := Oom.fuse_left _ _ _ _ _ _ q505 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q507 := Oom.fuse_cancel _ _ _ _ _ _ q506 q496 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q508 := Oom.fuse_both _ _ _ _ _ _ q507 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   let q510 := Oom.L q6
   have q513 := fun (q509 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q496 (Oom.dot (Int.ofNat 1) q510 (Oom.dot (Int.ofNat 1) q30 Oom.dotZ))))) (q511 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q496 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q7)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q496 _ _ _ (@Oom.Order.step _ _ q30 q510 _ _ rfl) rfl) q509) q511
   have q514 := Oom.fuse_cancel _ _ _ _ _ _ q465 q30 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q515 := Oom.fuse_left _ _ _ _ _ _ q514 q510 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q516 := Oom.fuse_cancel _ _ _ _ _ _ q515 q496 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q517 := Oom.fuse_both _ _ _ _ _ _ q516 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   let q519 := Oom.L q5
   have q522 := fun (q518 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q510 (Oom.dot (Int.ofNat 1) q519 (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ))))) (q520 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q510 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q6)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q510 _ _ _ (@Oom.Order.step _ _ _ q519 _ _ rfl) rfl) q518) q520
   have q523 := Oom.fuse_left _ _ _ _ _ _ q465 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q524 := Oom.fuse_left _ _ _ _ _ _ q523 q519 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q525 := Oom.fuse_cancel _ _ _ _ _ _ q524 q510 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q526 := Oom.fuse_both _ _ _ _ _ _ q525 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q527 := Oom.fuse_left _ _ _ _ _ _ q78 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q528 := Oom.fuse_cancel _ _ _ _ _ _ q527 q519 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q529 := Oom.fuse_both _ _ _ _ _ _ q528 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q530 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q519 q81)) (Oom.Laws.L_leRow _ _ (@Base.P_M c.k c.M q2))
   have q531 := Oom.fuse_pos _ _ _ _ _ _ q529 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q411 q530
   have q532 := Oom.fuse_neg _ _ _ _ _ _ q526 rfl rfl rfl false false q531
   have q533 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 12)
   have q534 := Oom.fuse_cancel _ _ _ _ _ _ q533 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q535 := Oom.fuse_both _ _ _ _ _ _ q534 Oom.dotU (Int.negSucc 1) (Int.negSucc 9) (Int.negSucc 0) rfl
   have q538 := fun (q536 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q28 (Oom.dot (Int.negSucc 0) (Oom.L 1024) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Base.P_min c.k c.M q2) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ _ q28 _ _ rfl) q536)
   have q539 := Oom.fuse_left _ _ _ _ _ _ q23 (Oom.L 1024) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q540 := Oom.fuse_cancel _ _ _ _ _ _ q539 q28 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q541 := Oom.fuse_both _ _ _ _ _ _ q540 Oom.dotU (Int.ofNat 0) (Int.negSucc 9) (Int.ofNat 10) rfl
   have q542 := Oom.fuse_cancel _ _ _ _ _ _ q36 (Oom.L 1024) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q543 := Oom.fuse_both _ _ _ _ _ _ q542 Oom.dotU (Int.ofNat 10) (Int.negSucc 9) (Int.ofNat 0) rfl
   have q544 := Oom.fuse_pos _ _ _ _ _ _ q543 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1024 rfl 10 (@Eq.refl Bool true)))
   have q545 := Oom.fuse_neg _ _ _ _ _ _ q541 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q544
   have q546 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q538 q545)
   have q547 := Oom.fuse_pos _ _ _ _ _ _ q535 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q546
   have q548 := Oom.fuse_cancel _ _ _ _ _ _ q465 q510 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q549 := Oom.fuse_both _ _ _ _ _ _ q548 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) rfl
   have q550 := Oom.fuse_neg _ _ _ _ _ _ q549 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q547
   have q551 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q522 q532 q550)
   have q552 := Oom.fuse_cancel _ _ _ _ _ _ q78 q510 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q553 := Oom.fuse_both _ _ _ _ _ _ q552 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q554 := Oom.fuse_pos _ _ _ _ _ _ q553 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q551
   have q555 := Oom.fuse_neg _ _ _ _ _ _ q517 rfl rfl rfl false false q554
   have q558 := fun (q556 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q30 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.k_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ _ q30 _ _ rfl) q556)
   have q559 := Oom.fuse_left _ _ _ _ _ _ q23 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q560 := Oom.fuse_cancel _ _ _ _ _ _ q559 q30 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q561 := Oom.fuse_both _ _ _ _ _ _ q560 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q562 := Oom.fuse_cancel _ _ _ _ _ _ q36 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q563 := Oom.fuse_both _ _ _ _ _ _ q562 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q564 := Oom.fuse_pos _ _ _ _ _ _ q563 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
   have q565 := Oom.fuse_neg _ _ _ _ _ _ q561 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q564
   have q566 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q558 q565)
   have q567 := Oom.fuse_left _ _ _ _ _ _ q36 q28 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q568 := Oom.fuse_cancel _ _ _ _ _ _ q567 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q569 := Oom.fuse_both _ _ _ _ _ _ q568 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
   have q570 := Oom.fuse_pos _ _ _ _ _ _ q569 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q547 q566
   have q571 := Oom.fuse_cancel _ _ _ _ _ _ q500 q496 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q572 := Oom.fuse_both _ _ _ _ _ _ q571 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q573 := Oom.fuse_neg _ _ _ _ _ _ q572 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q570
   have q574 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q513 q555 q573)
   have q575 := Oom.fuse_pos _ _ _ _ _ _ q508 rfl rfl rfl true _ q411 q574
   have q576 := Oom.fuse_neg _ _ _ _ _ _ q504 rfl rfl rfl false false q575
   have q577 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 13)
   have q578 := Oom.fuse_cancel _ _ _ _ _ _ q577 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q579 := Oom.fuse_both _ _ _ _ _ _ q578 Oom.dotU (Int.negSucc 2) (Int.negSucc 9) (Int.negSucc 0) rfl
   have q580 := Oom.fuse_pos _ _ _ _ _ _ q579 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q546
   have q581 := Oom.fuse_both _ _ _ _ _ _ q568 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
   have q582 := Oom.fuse_pos _ _ _ _ _ _ q581 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q580 q566
   have q583 := Oom.fuse_cancel _ _ _ _ _ _ q500 q480 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q584 := Oom.fuse_both _ _ _ _ _ _ q583 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q585 := Oom.fuse_neg _ _ _ _ _ _ q584 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q582
   have q586 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q499 q576 q585)
   have q587 := Oom.fuse_pos _ _ _ _ _ _ q494 rfl rfl rfl true _ q83 q586
   have q588 := Oom.fuse_neg _ _ _ _ _ _ q489 rfl rfl rfl false false q587
   have q589 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 23)
   have q590 := Oom.fuse_cancel _ _ _ _ _ _ q589 q28 (Int.negSucc 1) (Int.ofNat 1) rfl
   have q591 := Oom.fuse_both _ _ _ _ _ _ q590 Oom.dotU (Int.negSucc 2) (Int.negSucc 9) (Int.negSucc 0) rfl
   have q592 := Oom.fuse_pos _ _ _ _ _ _ q591 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q546
   have q593 := Oom.fuse_left _ _ _ _ _ _ q36 q28 (Int.negSucc 1) (Int.negSucc 1) rfl
   have q594 := Oom.fuse_cancel _ _ _ _ _ _ q593 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q595 := Oom.fuse_both _ _ _ _ _ _ q594 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
   have q596 := Oom.fuse_pos _ _ _ _ _ _ q595 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q592 q566
   have q597 := Oom.fuse_cancel _ _ _ _ _ _ q485 q451 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q598 := Oom.fuse_both _ _ _ _ _ _ q597 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q599 := Oom.fuse_neg _ _ _ _ _ _ q598 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q596
   have q600 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q483 q588 q599)
   have q601 := Oom.fuse_pos _ _ _ _ _ _ q464 rfl rfl rfl true _ q478 q600
   have q602 := Oom.fuse_neg _ _ _ _ _ _ q459 rfl rfl rfl false false q601
   have q603 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3)
   have q604 := Oom.fuse_left _ _ _ _ _ _ q603 q28 (Int.negSucc 2) (Int.negSucc 0) rfl
   have q605 := Oom.fuse_cancel _ _ _ _ _ _ q604 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q606 := Oom.fuse_both _ _ _ _ _ _ q605 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q607 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 11)
   have q608 := Oom.fuse_cancel _ _ _ _ _ _ q607 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q609 := Oom.fuse_both _ _ _ _ _ _ q608 Oom.dotU (Int.negSucc 0) (Int.negSucc 9) (Int.negSucc 0) rfl
   have q610 := Oom.fuse_pos _ _ _ _ _ _ q609 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q546
   have q611 := Oom.fuse_pos _ _ _ _ _ _ q606 rfl rfl rfl true _ q610 q566
   have q612 := Oom.fuse_cancel _ _ _ _ _ _ q439 q450 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q613 := Oom.fuse_both _ _ _ _ _ _ q612 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q614 := Oom.fuse_neg _ _ _ _ _ _ q613 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q611
   have q615 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q455 q602 q614)
   have q616 := Oom.fuse_cancel _ _ _ _ _ _ q445 q450 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q617 := Oom.fuse_both _ _ _ _ _ _ q616 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q618 := Oom.fuse_pos _ _ _ _ _ _ q617 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q615
   have q619 := Oom.fuse_left _ _ _ _ _ _ q439 q450 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q620 := Oom.fuse_cancel _ _ _ _ _ _ q619 q440 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q621 := Oom.fuse_both _ _ _ _ _ _ q620 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q622 := Oom.fuse_neg _ _ _ _ _ _ q621 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q618
   have q623 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
   have q624 := Oom.fuse_both _ _ _ _ _ _ q623 q28 (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q625 := Oom.fuse_cancel _ _ _ _ _ _ q624 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
   let q626 := Oom.L q12
   have q627 := Oom.fuse_cancel _ _ _ _ _ _ q625 q626 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q628 := Oom.fuse_both _ _ _ _ _ _ q627 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) rfl
   let q630 := Oom.L q11
   have q633 := fun (q629 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q626 (Oom.dot (Int.ofNat 1) q630 (Oom.dot (Int.ofNat 1) q30 Oom.dotZ))))) (q631 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q626 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q12)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q626 _ _ _ (@Oom.Order.step _ _ q30 q630 _ _ rfl) rfl) q629) q631
   have q634 := Oom.fuse_left _ _ _ _ _ _ q465 q519 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q635 := Oom.fuse_cancel _ _ _ _ _ _ q634 q630 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q636 := Oom.fuse_both _ _ _ _ _ _ q635 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q637 := Oom.fuse_cancel _ _ _ _ _ _ q78 q519 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q638 := Oom.fuse_both _ _ _ _ _ _ q637 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q639 := Oom.fuse_pos _ _ _ _ _ _ q638 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q530
   have q640 := Oom.fuse_neg _ _ _ _ _ _ q636 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q639
   have q641 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q630 (Oom.dot (Int.ofNat 1) q519 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@Euc.Frame.le c.k q3)) q640
   have q642 := Oom.fuse_cancel _ _ _ _ _ _ q78 q630 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q643 := Oom.fuse_both _ _ _ _ _ _ q642 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q644 := Oom.fuse_pos _ _ _ _ _ _ q643 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q641)
   have q645 := Oom.fuse_left _ _ _ _ _ _ q514 q630 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q646 := Oom.fuse_cancel _ _ _ _ _ _ q645 q626 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q647 := Oom.fuse_both _ _ _ _ _ _ q646 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q648 := Oom.fuse_neg _ _ _ _ _ _ q647 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q644
   have q649 := Oom.fuse_cancel _ _ _ _ _ _ q500 q626 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q650 := Oom.fuse_both _ _ _ _ _ _ q649 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q651 := Oom.fuse_both _ _ _ _ _ _ q568 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q652 := Oom.fuse_pos _ _ _ _ _ _ q651 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q610 q566
   have q653 := Oom.fuse_neg _ _ _ _ _ _ q650 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q652
   have q654 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q633 q648 q653)
   have q655 := Oom.fuse_pos _ _ _ _ _ _ q628 rfl rfl rfl true _ q610 q654
   have q656 := Oom.fuse_left _ _ _ _ _ _ q439 q626 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q657 := Oom.fuse_cancel _ _ _ _ _ _ q656 q440 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q658 := Oom.fuse_both _ _ _ _ _ _ q657 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q659 := Oom.fuse_neg _ _ _ _ _ _ q658 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q655
   have q660 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q440 (Oom.dot (Int.ofNat 1) q450 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q440
     (Oom.dot (Int.ofNat 1) q626 Oom.dotZ)))) _ q448 q622 q659
   have q661 := Oom.fuse_pos _ _ _ _ _ _ q447 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q660)
   have q662 := Oom.fuse_neg _ _ _ _ _ _ q443 rfl rfl rfl false false q661
   have q663 := Oom.fuse_left _ _ _ _ _ _ q23 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q664 := Oom.fuse_right _ _ _ _ _ _ q663 q28 (Int.ofNat 3) (Int.negSucc 2) rfl
   have q665 := Oom.fuse_right _ _ _ _ _ _ q664 q30 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q666 := Oom.fuse_cancel _ _ _ _ _ _ q665 q18 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q667 := Oom.fuse_both _ _ _ _ _ _ q666 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) rfl
   have q668 := Oom.fuse_left _ _ _ _ _ _ q36 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q669 := Oom.fuse_left _ _ _ _ _ _ q668 q28 (Int.negSucc 2) (Int.negSucc 2) rfl
   have q670 := Oom.fuse_cancel _ _ _ _ _ _ q669 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q671 := Oom.fuse_both _ _ _ _ _ _ q670 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q672 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 1)
   have q673 := Oom.fuse_left _ _ _ _ _ _ q672 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q674 := Oom.fuse_cancel _ _ _ _ _ _ q673 q28 (Int.negSucc 2) (Int.ofNat 1) rfl
   have q675 := Oom.fuse_both _ _ _ _ _ _ q674 Oom.dotU (Int.negSucc 2) (Int.negSucc 9) (Int.negSucc 32) rfl
   have q676 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 33)
   have q677 := Oom.fuse_cancel _ _ _ _ _ _ q676 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q678 := Oom.fuse_both _ _ _ _ _ _ q677 Oom.dotU (Int.negSucc 32) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q679 := Oom.fuse_pos _ _ _ _ _ _ q678 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
   have q680 := Oom.fuse_pos _ _ _ _ _ _ q675 rfl rfl rfl true _ q679 q546
   have q681 := Oom.fuse_pos _ _ _ _ _ _ q671 rfl rfl rfl true _ q680 q566
   have q682 := Oom.fuse_neg _ _ _ _ _ _ q667 rfl rfl rfl false false q681
   have q683 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q18 (Oom.dot (Int.ofNat 1) q440 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q18 (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q437 q662 q682
   have q684 := Oom.fuse_pos _ _ _ _ _ _ q43 rfl rfl rfl true _ q436 (Oom.FM.Forward.toHolds _ _ q683)
   have q685 := Oom.fuse_neg _ _ _ _ _ _ q35 rfl rfl rfl false false q684
   have q686 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 96) (Int.ofNat 1)
   have q687 := Oom.fuse_left _ _ _ _ _ _ q686 q24 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q688 := Oom.fuse_right _ _ _ _ _ _ q687 q161 (Int.ofNat 1) (Int.ofNat 96) rfl
   have q689 := Oom.fuse_left _ _ _ _ _ _ q688 q26 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q690 := Oom.fuse_cancel _ _ _ _ _ _ q689 q28 (Int.ofNat 96) (Int.negSucc 0) rfl
   have q691 := Oom.fuse_both _ _ _ _ _ _ q690 Oom.dotU (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 5) rfl
   have q692 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 103999999999999999999999999999999999999999999999999999904) (Int.ofNat 1)
   have q693 := Oom.fuse_left _ _ _ _ _ _ q692 q24 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q694 := @Eq.refl ℤ (Int.negSucc 103999999999999999999999999999999999999999999999999999903999999999999999999)
   have q695 := Oom.fuse_right _ _ _ _ _ _ q693 q167 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999903999999999999999999) q694
   have q696 := Oom.fuse_cancel _ _ _ _ _ _ q695 q161 (Int.negSucc 103999999999999999999999999999999999999999999999999999903) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q697 := Oom.fuse_both _ _ _ _ _ _ q696 Oom.dotU (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 5) rfl
   have q698 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 103999999999999999999999999999999999999999999999999999904000000000000000000) (Int.ofNat 1)
   have q699 := Oom.fuse_left _ _ _ _ _ _ q698 q24 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q700 := Oom.fuse_cancel _ _ _ _ _ _ q699 q167 (Int.negSucc 103999999999999999999999999999999999999999999999999999903999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q701 := @Eq.refl ℤ (Int.negSucc 103999999999999999999999999999999999999999999999999999904000000000000000000000000000000000005)
   have q702 := Oom.fuse_both _ _ _ _ _ _ q700 Oom.dotU (Int.negSucc 5) (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999904000000000000000000000000000000000005) q701
   have q703 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 103999999999999999999999999999999999999999999999999999904000000000000000000000000000000000006)
   have q704 := Oom.fuse_cancel _ _ _ _ _ _ q703 q24 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q705 := Oom.fuse_both _ _ _ _ _ _ q704 Oom.dotU (Int.negSucc 103999999999999999999999999999999999999999999999999999904000000000000000000000000000000000005) (Int.ofNat 0) (Int.negSucc 0) q701
   have q706 := Oom.fuse_pos _ _ _ _ _ _ q705 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q291
   have q707 := Oom.fuse_pos _ _ _ _ _ _ q702 rfl rfl rfl true _ q706 q183
   have q708 := Oom.fuse_pos _ _ _ _ _ _ q697 rfl rfl rfl true _ q707 q203
   have q709 := Oom.fuse_both _ _ _ _ _ _ q276 q161 (Int.ofNat 96) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999903) rfl
   have q710 := Oom.fuse_cancel _ _ _ _ _ _ q709 q26 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q711 := Oom.fuse_both _ _ _ _ _ _ q710 Oom.dotU (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
   have q712 := Oom.fuse_pos _ _ _ _ _ _ q711 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q708 q266
   have q713 := Oom.fuse_pos _ _ _ _ _ _ q691 rfl rfl rfl true _ q712 (Oom.FM.Forward.toHolds _ _ q360)
   have q714 := Oom.fuse_left _ _ _ _ _ _ q38 q28 (Int.ofNat 96) (Int.ofNat 96) rfl
   have q715 := Oom.fuse_cancel _ _ _ _ _ _ q714 q30 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q716 := Oom.fuse_both _ _ _ _ _ _ q715 Oom.dotU (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
   have q717 := Oom.fuse_pos _ _ _ _ _ _ q716 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q713 q566
   have q718 := Oom.fuse_cancel _ _ _ _ _ _ q31 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q719 := Oom.fuse_both _ _ _ _ _ _ q718 Oom.dotU (Int.negSucc 0) (Int.ofNat 5) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
   have q720 := Oom.fuse_neg _ _ _ _ _ _ q719 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q717
   have q721 := Oom.fuse_cancel _ _ _ _ _ _ q36 q24 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q722 := Oom.fuse_cancel _ _ _ _ _ _ q721 q26 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q723 := Oom.fuse_left _ _ _ _ _ _ q722 q28 (Int.negSucc 95) (Int.negSucc 95) rfl
   have q724 := Oom.fuse_left _ _ _ _ _ _ q723 q30 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q725 := Oom.fuse_cancel _ _ _ _ _ _ q724 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q726 := Oom.fuse_both _ _ _ _ _ _ q725 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
   have q727 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 5)
   have q728 := Oom.fuse_both _ _ _ _ _ _ q727 q28 (Int.negSucc 95) (Int.ofNat 1) (Int.negSucc 18) rfl
   have q729 := Oom.fuse_cancel _ _ _ _ _ _ q728 q30 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q730 := Oom.fuse_both _ _ _ _ _ _ q729 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 1) rfl
   have q731 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 19) (Int.ofNat 189)
   have q732 := Oom.fuse_cancel _ _ _ _ _ _ q731 q28 (Int.negSucc 18) (Int.ofNat 1) rfl
   have q733 := Oom.fuse_both _ _ _ _ _ _ q732 Oom.dotU (Int.ofNat 1) (Int.negSucc 9) (Int.negSucc 0) rfl
   have q734 := Oom.fuse_pos _ _ _ _ _ _ q733 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q546
   have q735 := Oom.fuse_pos _ _ _ _ _ _ q730 rfl rfl rfl true _ q734 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_leRow _ _ (@Base.P_k _ _ q2)))
   have q739 := Oom.fuse_right _ _ _ _ _ _ q23 q24 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q740 := Oom.fuse_right _ _ _ _ _ _ q739 q26 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q741 := Oom.fuse_left _ _ _ _ _ _ q740 q91 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q742 := Oom.fuse_cancel _ _ _ _ _ _ q741 q17 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q743 := Oom.fuse_both _ _ _ _ _ _ q742 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q746 := fun (q744 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q91 q110))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (@Focus.w_eq c f))) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q106 q91 _ q110 rfl) q744)
   have q751 := fun (q747 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q106 (Oom.dot (Int.negSucc 0) q107 (Oom.dot (Int.negSucc 0) q108 Oom.dotZ))))) (q748 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q108 Oom.dotZ))) (q749 : Oom.Miss false q272) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q106 _ _ _ (@Oom.Order.step _ _ q108 q107 _ _ rfl) rfl) q747) q748 q749
   have q752 := Oom.fuse_left _ _ _ _ _ _ q740 q108 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q753 := Oom.fuse_left _ _ _ _ _ _ q752 q107 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q754 := Oom.fuse_cancel _ _ _ _ _ _ q753 q106 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q755 := Oom.fuse_both _ _ _ _ _ _ q754 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q756 := Oom.fuse_left _ _ _ _ _ _ q36 q24 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q757 := Oom.fuse_cancel _ _ _ _ _ _ q756 q26 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q758 := Oom.fuse_left _ _ _ _ _ _ q757 q108 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q759 := Oom.fuse_cancel _ _ _ _ _ _ q758 q107 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q760 := Oom.fuse_both _ _ _ _ _ _ q759 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q762 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.binary c f))
   have q764 := fun (q761 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q108 (Oom.dot (Int.negSucc 0) q122 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q762 (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q122 q108 _ _ rfl) q761)
   have q765 := Oom.fuse_left _ _ _ _ _ _ q739 q122 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q766 := Oom.fuse_cancel _ _ _ _ _ _ q765 q108 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q767 := Oom.fuse_both _ _ _ _ _ _ q766 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q768 := Oom.fuse_cancel _ _ _ _ _ _ q721 q122 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q769 := Oom.fuse_both _ _ _ _ _ _ q768 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q770 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ f.bits))
   have q771 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q122 (Oom.dot (Int.negSucc 0) q24 Oom.dotZ))) q770
   have q772 := Oom.fuse_pos _ _ _ _ _ _ q769 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q771
   have q773 := Oom.fuse_neg _ _ _ _ _ _ q767 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q772
   have q774 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q764 q773)
   have q775 := Oom.fuse_cancel _ _ _ _ _ _ q721 q108 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q776 := Oom.fuse_both _ _ _ _ _ _ q775 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q777 := Oom.fuse_pos _ _ _ _ _ _ q776 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q774
   have q778 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q105) _ (shield_eq 104) (@Eq.refl Bool true)
   have q779 := Oom.fuse_right _ _ _ _ _ _ q137 q26 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q780 := Oom.fuse_left _ _ _ _ _ _ q779 q139 (Int.negSucc 103) (Int.negSucc 0) rfl
   have q781 := Oom.fuse_cancel _ _ _ _ _ _ q780 q107 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q782 := Oom.fuse_both _ _ _ _ _ _ q781 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q785 := fun (q783 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q139 (Oom.dot (Int.negSucc 0) q145 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.s_eq c)))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q145 q139 _ _ rfl) q783)
   have q786 := Oom.fuse_right _ _ _ _ _ _ q23 q26 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q787 := Oom.fuse_left _ _ _ _ _ _ q786 q145 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q788 := Oom.fuse_cancel _ _ _ _ _ _ q787 q139 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q789 := Oom.fuse_both _ _ _ _ _ _ q788 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q790 := Oom.fuse_cancel _ _ _ _ _ _ q36 q26 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q791 := Oom.fuse_cancel _ _ _ _ _ _ q790 q145 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q792 := Oom.fuse_both _ _ _ _ _ _ q791 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q793 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q145 (Oom.dot (Int.negSucc 0) q26 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S)))
   have q794 := Oom.fuse_pos _ _ _ _ _ _ q792 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q793
   have q795 := Oom.fuse_neg _ _ _ _ _ _ q789 rfl rfl rfl false false q794
   have q796 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q785 q795)
   have q797 := Oom.fuse_cancel _ _ _ _ _ _ q790 q139 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q798 := Oom.fuse_both _ _ _ _ _ _ q797 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q799 := Oom.fuse_pos _ _ _ _ _ _ q798 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q796
   have q800 := Oom.fuse_neg _ _ _ _ _ _ q782 rfl rfl rfl false false q799
   have q801 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q107 (Oom.dot (Int.negSucc 103) q139 Oom.dotZ)))) _ q778 q800
   have q802 := Oom.fuse_pos _ _ _ _ _ _ q760 rfl rfl rfl true _ q777 (Oom.FM.Forward.toHolds _ _ q801)
   have q803 := Oom.fuse_neg _ _ _ _ _ _ q755 rfl rfl rfl false false q802
   have q804 := Oom.fuse_right _ _ _ _ _ _ q36 q24 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q805 := Oom.fuse_cancel _ _ _ _ _ _ q804 q108 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q806 := Oom.fuse_both _ _ _ _ _ _ q805 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q807 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q808 := Oom.fuse_pos _ _ _ _ _ _ q807 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q291
   have q809 := Oom.fuse_pos _ _ _ _ _ _ q806 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q808 q774
   let q810 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q106 (Oom.dot (Int.negSucc 103) q26 (Oom.dot (Int.negSucc 0) q24 Oom.dotZ)))
   have q811 := Oom.FM.Forward.constImp (Oom.Miss false q810) _ q809
   have q812 := Oom.fuse_right _ _ _ _ _ _ q36 q26 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q813 := Oom.fuse_cancel _ _ _ _ _ _ q812 q107 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q814 := Oom.fuse_both _ _ _ _ _ _ q813 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q815 := Oom.fuse_pos _ _ _ _ _ _ q187 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q183
   have q816 := Oom.fuse_pos _ _ _ _ _ _ q170 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q815 q203
   have q817 := Oom.fuse_pos _ _ _ _ _ _ q164 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q816 q266
   have q818 := Oom.fuse_pos _ _ _ _ _ _ q814 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q817 (Oom.FM.Forward.toHolds _ _ q801)
   have q819 := Oom.FM.Forward.constImp (Oom.Miss false q810) _ q818
   have q820 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q751 q803 q811 q819)
   have q821 := Oom.fuse_cancel _ _ _ _ _ _ q722 q106 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q822 := Oom.fuse_both _ _ _ _ _ _ q821 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q823 := Oom.fuse_pos _ _ _ _ _ _ q822 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q820
   have q824 := Oom.fuse_left _ _ _ _ _ _ q740 q106 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q825 := Oom.fuse_cancel _ _ _ _ _ _ q824 q91 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q826 := Oom.fuse_both _ _ _ _ _ _ q825 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q827 := Oom.fuse_neg _ _ _ _ _ _ q826 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q823
   have q828 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q746 q827)
   have q829 := Oom.fuse_cancel _ _ _ _ _ _ q722 q91 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q830 := Oom.fuse_both _ _ _ _ _ _ q829 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q831 := Oom.fuse_pos _ _ _ _ _ _ q830 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q828
   have q832 := Oom.fuse_neg _ _ _ _ _ _ q743 rfl rfl rfl true true q831
   have q835 := fun (q1 : Nat.lt f.w q15) => have q738 := (fun (q736 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q17 (Oom.dot (Int.negSucc 0) q91 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q91 q17 _ _ rfl) q736) :); have q833 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q738 q832) :); have q834 := (Oom.fuse_pos _ _ _ _ _ _ q726 rfl rfl rfl false _ q735 q833 :);
     (Oom.FM.Forward.lift2 _ _ _ q22 q685 q720 q834 :)
   exact Nat.le_of_not_gt q835)

private lemma cancel :
    f.v * g.rate₁ + (f.v + (g.excess f : ℝ)) * g.rate₂ ≤
    g.credit f + 3 * (f.w : ℝ) := by
  have prod : f.v * margin c.M = f.w := by
    have hr : 0 < radixD c.M := by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 10000000000000000000000)
                                    have q3 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q4 := Oom.fuse_both _ _ _ _ _ _ q3 Oom.dotU (Int.negSucc 0) (Int.negSucc 9999999999999999999998) (Int.negSucc 0) rfl
                                    let q6 := Oom.L (radixD c.M)
                                    have q9 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                    have q10 := Oom.fuse_left _ _ _ _ _ _ q9 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q11 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.ofNat 0) (Int.negSucc 9999999999999999999998) (Int.ofNat 9999999999999999999999) (@Eq.refl ℤ (Int.ofNat 9999999999999999999999))
                                    let q14 := shield 10000 * c.M
                                    let q15 := q14 - 1
                                    let q16 := Oom.L (2 ^ q15)
                                    have q18 := fun (q13 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) q16 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)
                                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q16 q6 _ _ rfl) q13)
                                    let q20 := Oom.V q15
                                    let q21 := Oom.V q14
                                    have q23 := fun (q19 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q20 (Oom.dot (Int.ofNat 1) (Oom.V 1) (Oom.dot (Int.negSucc 0) q21 Oom.dotZ))))) => Oom.Laws.V_sub_lo _ _ _ rfl
                                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q20 _ _ _ (@Oom.Order.step _ _ q21 _ _ _ rfl) rfl) q19)
                                    have q24 := Oom.fuse_left _ _ _ _ _ _ q9 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q25 := Oom.fuse_left _ _ _ _ _ _ q24 (Oom.V 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q26 := Oom.fuse_cancel _ _ _ _ _ _ q25 q20 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q27 := Oom.fuse_both _ _ _ _ _ _ q26 Oom.dotU (Int.ofNat 0) (Int.negSucc 9999999999999999999998) (Int.ofNat 9999999999999999999999) (@Eq.refl ℤ (Int.ofNat 9999999999999999999999))
                                    have q28 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                    have q29 := Oom.fuse_left _ _ _ _ _ _ q28 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 (Oom.V 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                    have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 9999999999999999999999) (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (@Eq.refl ℤ (Int.ofNat 10000000000000000000000))
                                    have q32 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ q14) _ (shield_eq 10000)
                                    have q33 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                                    have q34 := Oom.fuse_left _ _ _ _ _ _ q33 (Oom.V c.M) (Int.negSucc 9999) (Int.negSucc 0) rfl
                                    have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 q21 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.negSucc 9999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                    have q37 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q38 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                    have q41 := fun (q39 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                      (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q39)
                                    have q42 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                    have q43 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q42)
                                    have q44 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                    have q46 := Oom.fuse_pos _ _ _ _ _ _ q45 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q43
                                    have q47 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q48 := Oom.fuse_cancel _ _ _ _ _ _ q47 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                    have q50 := Oom.fuse_neg _ _ _ _ _ _ q49 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q46
                                    have q51 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q41 q50)
                                    have q52 := Oom.fuse_pos _ _ _ _ _ _ q38 rfl rfl rfl true _ Oom.miss_zero q51
                                    have q53 := Oom.fuse_neg _ _ _ _ _ _ q36 rfl rfl rfl false false q52
                                    have q54 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q21 (Oom.dot (Int.negSucc 9999) (Oom.V c.M) Oom.dotZ)))) _ q32 q53
                                    have q55 := Oom.fuse_cancel _ _ _ _ _ _ q28 q21 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 10000000000000000000000) (Int.negSucc 9999999999999999999999) (Int.ofNat 0) rfl
                                    have q57 := Oom.fuse_pos _ _ _ _ _ _ q56 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q54)
                                    have q58 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 1) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 1)))
                                    have q59 := Oom.fuse_pos _ _ _ _ _ _ q31 rfl rfl rfl true _ q57 q58
                                    have q60 := Oom.fuse_neg _ _ _ _ _ _ q27 rfl rfl rfl false false q59
                                    have q61 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q23 q60)
                                    have q62 := Oom.fuse_cancel _ _ _ _ _ _ q28 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.ofNat 9999999999999999999999) (Int.negSucc 9999999999999999999998) (Int.ofNat 0) rfl
                                    have q64 := Oom.fuse_pos _ _ _ _ _ _ q63 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q61
                                    have q65 := Oom.fuse_left _ _ _ _ _ _ q9 q20 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q66 := Oom.fuse_cancel _ _ _ _ _ _ q65 q16 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q67 := Oom.fuse_both _ _ _ _ _ _ q66 Oom.dotU (Int.ofNat 0) (Int.negSucc 9999999999999999999998) (Int.ofNat 9999999999999999999999) (@Eq.refl ℤ (Int.ofNat 9999999999999999999999))
                                    have q68 := Oom.fuse_neg _ _ _ _ _ _ q67 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q64
                                    have q69 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q16 (Oom.dot (Int.negSucc 0) q20 Oom.dotZ)))) _ (@Oom.Laws.L_powTwo_lo q15 _ rfl) q68
                                    have q70 := Oom.fuse_cancel _ _ _ _ _ _ q28 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 9999999999999999999999) (Int.negSucc 9999999999999999999998) (Int.ofNat 0) rfl
                                    have q72 := Oom.fuse_pos _ _ _ _ _ _ q71 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q69)
                                    have q73 := Oom.fuse_left _ _ _ _ _ _ q9 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q74 := Oom.fuse_cancel _ _ _ _ _ _ q73 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 0) (Int.negSucc 9999999999999999999998) (Int.ofNat 9999999999999999999999) (@Eq.refl ℤ (Int.ofNat 9999999999999999999999))
                                    have q76 := Oom.fuse_neg _ _ _ _ _ _ q75 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q72
                                    have q77 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q18 q76)
                                    have q78 := Oom.fuse_cancel _ _ _ _ _ _ q28 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.ofNat 9999999999999999999999) (Int.negSucc 9999999999999999999998) (Int.ofNat 0) rfl
                                    have q80 := Oom.fuse_pos _ _ _ _ _ _ q79 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q77
                                    have q81 := Oom.fuse_neg _ _ _ _ _ _ q12 rfl rfl rfl false false q80
                                    have q84 := fun (q1 : Nat.le (radixD c.M) 0) => have q8 := (fun (q5 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) (Oom.dot (Int.negSucc 0) q6 Oom.dotZ)))) =>
                                      Oom.Laws.L_leRow _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q6 _ _ _ rfl) q5) :); have q82 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q8 q81) :);
                                      have q83 := (Oom.fuse_pos _ _ _ _ _ _ q4 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q82 :); (Oom.Laws.L_zeroRow _ rfl q83 :)
                                    exact Nat.lt_of_not_ge q84)
    rw [margin, f.v_eq]
    push_cast
    field_simp
  have round := rounding g f
  unfold rate₂ at *
  unfold credit cap₁ cap₂ rate₁
  push_cast
  linear_combination round + 2 * prod

private lemma shrink (m : ℕ) (le : m ≤ g.cap * f.w) :
    (g.market.ε : ℝ) * m ≤ f.w := by
  have pos : 0 < g.cap := by (set_option backward.isDefEq.respectTransparency false in
                              have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 10001)
                              have q3 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q4 := Oom.fuse_both _ _ _ _ _ _ q3 Oom.dotU (Int.negSucc 0) (Int.negSucc 9999) (Int.negSucc 0) rfl
                              let q6 := Oom.L (Base.cap g.toBase)
                              have q9 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                              have q10 := Oom.fuse_left _ _ _ _ _ _ q9 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q11 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.ofNat 0) (Int.negSucc 9999) (Int.ofNat 10000) (@Eq.refl ℤ (Int.ofNat 10000))
                              let q14 := Oom.L (g.P ^ shield 1000)
                              have q16 := fun (q13 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) q14 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _
                                (@Oom.Order.step _ _ q14 q6 _ _ rfl) q13)
                              have q17 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000)
                              let q18 := Oom.L g.P
                              have q19 := Oom.fuse_left _ _ _ _ _ _ q17 q18 (Int.negSucc 999) (Int.negSucc 0) rfl
                              have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 q14 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 0) (Int.negSucc 9999) (Int.ofNat 10) (@Eq.refl ℤ (Int.ofNat 10000))
                              have q22 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                              have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 q18 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q24 := Oom.fuse_both _ _ _ _ _ _ q23 Oom.dotU (Int.ofNat 10) (Int.negSucc 9) (Int.ofNat 0) rfl
                              have q27 := fun (q25 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q18 (Oom.dot (Int.negSucc 0) (Oom.L 1024) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Base.P_min c.k c.M g.toBase)
                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q18 _ _ rfl) q25)
                              have q28 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.L 1024) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q18 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.negSucc 9) (Int.ofNat 10) rfl
                              have q31 := Oom.fuse_cancel _ _ _ _ _ _ q22 (Oom.L 1024) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 10) (Int.negSucc 9) (Int.ofNat 0) rfl
                              have q33 := Oom.fuse_pos _ _ _ _ _ _ q32 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1024 rfl 10 (@Eq.refl Bool true)))
                              have q34 := Oom.fuse_neg _ _ _ _ _ _ q30 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q33
                              have q35 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q27 q34)
                              have q36 := Oom.fuse_pos _ _ _ _ _ _ q24 rfl rfl rfl true _ Oom.miss_zero q35
                              have q37 := Oom.fuse_neg _ _ _ _ _ _ q21 rfl rfl rfl false false q36
                              have q38 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q14 (Oom.dot (Int.negSucc 999) q18 Oom.dotZ)))) _ (@Oom.Laws.L_powRow_lo _ _ _ rfl 1000
                                (@shield_eq _) rfl) q37
                              have q39 := Oom.fuse_cancel _ _ _ _ _ _ q22 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q40 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.ofNat 10000) (Int.negSucc 9999) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q41 := Oom.fuse_pos _ _ _ _ _ _ q40 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q38)
                              have q42 := Oom.fuse_left _ _ _ _ _ _ q9 q14 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q43 := Oom.fuse_cancel _ _ _ _ _ _ q42 q6 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.ofNat 0) (Int.negSucc 9999) (Int.ofNat 10000) (@Eq.refl ℤ (Int.ofNat 10000))
                              have q45 := Oom.fuse_neg _ _ _ _ _ _ q44 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q41
                              have q46 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q16 q45)
                              have q47 := Oom.fuse_cancel _ _ _ _ _ _ q22 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 10000) (Int.negSucc 9999) (Int.ofNat 0) rfl
                              have q49 := Oom.fuse_pos _ _ _ _ _ _ q48 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q46
                              have q50 := Oom.fuse_neg _ _ _ _ _ _ q12 rfl rfl rfl false false q49
                              have q53 := fun (q1 : Nat.le (Base.cap g.toBase) 0) => have q8 := (fun (q5 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) (Oom.dot (Int.negSucc 0) q6 Oom.dotZ)))) =>
                                Oom.Laws.L_leRow _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q6 _ _ _ rfl) q5) :); have q51 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q8 q50) :);
                                have q52 := (Oom.fuse_pos _ _ _ _ _ _ q4 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q51 :); (Oom.Laws.L_zeroRow _ rfl q52 :)
                              exact Nat.lt_of_not_ge q53)
  change (↑((g.cap : ℚ)⁻¹) : ℝ) * m ≤ _
  push_cast
  apply (inv_mul_le_iff₀ (by positivity)).mpr
  exact_mod_cast le

set_option maxHeartbeats 4000000 in
/-- Joint bill for each anchor. -/
lemma charge_pair (K : g.K₁ f) (H : g.K₂ f)
    (v₁ : (g.stamp₁ f).valid K) (v₂ : (g.stamp₂ f (g.color f K)).valid H) :
    charges g.market K + charges g.market H ≤ g.credit f +
      7 * (f.w : ℝ) + toll c * (ticks (g.meter f K H) : ℝ) := by
  apply le_trans (add_le_add
    ((g.sound₁ f).price K v₁ _ (g.quote₁ f))
    ((g.sound₂ f _).price H v₂ _ (g.quote₂ f _ (g.safe f K v₁))))
  suffices h : _ ≤ g.credit f +
      7 * (f.w : ℝ) + g.N * (ticks (g.meter f K H) : ℝ) from
    h.trans (by gcongr; exact g.N_small)
  have b₁ : (g.B₁ : ℝ) ≤ f.w := by norm_cast; (set_option backward.isDefEq.respectTransparency false in
                                               have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                               let q3 := Oom.V c.R
                                               have q4 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q5 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L c.r) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q6 := Oom.fuse_cancel _ _ _ _ _ _ q5 (Oom.L g.B₁) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q7 := Oom.fuse_both _ _ _ _ _ _ q6 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                               have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q10 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L c.r) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q11 := Oom.fuse_both _ _ _ _ _ _ q10 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q12 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r_eq c))
                                               let q13 := Oom.L (2 ^ c.R)
                                               have q14 := Oom.fuse_left _ _ _ _ _ _ q4 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.L c.r) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q17 := Oom.fuse_cancel _ _ _ _ _ _ q9 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q19 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q13 (Oom.dot (Int.ofNat 1) q3 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R)))
                                               have q20 := Oom.fuse_pos _ _ _ _ _ _ q18 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q19
                                               have q21 := Oom.fuse_neg _ _ _ _ _ _ q16 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q20
                                               have q22 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.r) (Oom.dot (Int.ofNat 1) q13 Oom.dotZ)))) _ q12 q21
                                               have q23 := Oom.fuse_pos _ _ _ _ _ _ q11 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q22)
                                               have q24 := Oom.fuse_neg _ _ _ _ _ _ q7 rfl rfl rfl false false q23
                                               have q25 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104999999999999999999999999999999999999)
                                               have q26 := Oom.fuse_both _ _ _ _ _ _ q25 q3 (Int.ofNat 1) (Int.negSucc 104999999999999999999999999999999999999) (Int.negSucc 0) rfl
                                               have q27 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.L g.B₁) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q28 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q30 := Oom.V (shield 1000000000000000000 * c.R0)
                                               have q32 := fun (q29 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3 (Oom.dot (Int.negSucc 0) q30 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q30 q3 _ _ rfl) q29)
                                               have q33 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                               have q34 := Oom.fuse_left _ _ _ _ _ _ q33 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                               have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 q30 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q36 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                               have q37 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q36
                                               have q38 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q39 := Oom.fuse_both _ _ _ _ _ _ q38 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                               let q41 := Oom.V (shield 1000000000000000000 * c.M)
                                               have q43 := fun (q40 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q41 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q41 _ _ _ rfl) q40)
                                               have q44 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                               have q48 := fun (q46 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) =>
                                                 Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q46)
                                               have q49 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                               have q50 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q49)
                                               have q51 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                               have q53 := Oom.fuse_pos _ _ _ _ _ _ q52 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q50
                                               have q54 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q55 := Oom.fuse_cancel _ _ _ _ _ _ q54 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                               have q57 := Oom.fuse_neg _ _ _ _ _ _ q56 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q53
                                               have q58 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q48 q57)
                                               have q59 := Oom.fuse_pos _ _ _ _ _ _ q45 rfl rfl rfl true _ Oom.miss_zero q58
                                               have q60 := Oom.fuse_left _ _ _ _ _ _ q33 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                               have q61 := Oom.fuse_cancel _ _ _ _ _ _ q60 q41 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q62 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                               have q63 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q62
                                               have q64 := Oom.fuse_neg _ _ _ _ _ _ q63 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q59
                                               have q65 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q41 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q64
                                               have q66 := Oom.fuse_cancel _ _ _ _ _ _ q8 q41 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q67 := Oom.fuse_both _ _ _ _ _ _ q66 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                               have q68 := Oom.fuse_pos _ _ _ _ _ _ q67 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q65)
                                               have q69 := Oom.fuse_left _ _ _ _ _ _ q2 q41 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q70 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q62
                                               have q72 := Oom.fuse_neg _ _ _ _ _ _ q71 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q68
                                               have q73 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q43 q72)
                                               have q74 := Oom.fuse_pos _ _ _ _ _ _ q39 rfl rfl rfl true _ Oom.miss_zero q73
                                               have q75 := Oom.fuse_neg _ _ _ _ _ _ q37 rfl rfl rfl false false q74
                                               have q76 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q30 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q75
                                               have q77 := Oom.fuse_cancel _ _ _ _ _ _ q8 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q78 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                 (Int.ofNat 0) rfl
                                               have q79 := Oom.fuse_pos _ _ _ _ _ _ q78 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q76)
                                               have q80 := Oom.fuse_left _ _ _ _ _ _ q2 q30 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q81 := Oom.fuse_cancel _ _ _ _ _ _ q80 q3 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q82 := Oom.fuse_both _ _ _ _ _ _ q81 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q36
                                               have q83 := Oom.fuse_neg _ _ _ _ _ _ q82 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q79
                                               have q84 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q32 q83)
                                               have q85 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                               have q86 := Oom.fuse_cancel _ _ _ _ _ _ q85 q3 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q87 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                               have q88 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q87
                                               have q89 := Oom.fuse_pos _ _ _ _ _ _ q88 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q84
                                               have q93 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 104999999999999999999999999999999999999) (Int.ofNat 105000000000000000000000000000000000000) rfl
                                               have q94 := Oom.fuse_left _ _ _ _ _ _ q93 (Oom.L f.w) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q95 := Oom.fuse_cancel _ _ _ _ _ _ q94 (Oom.L g.B₁) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q96 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q98 := c.s ^ shield 104
                                               let q99 := Oom.L (f.d * q98)
                                               have q101 := fun (q97 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L f.w) (Oom.dot (Int.negSucc 0) q99 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _
                                                 (@Oom.eq_bwd _ _ (@Focus.w_eq c f))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q99 _ _ _ rfl) q97)
                                               let q103 := Oom.L q98
                                               let q104 := Oom.L f.d
                                               have q108 := fun (q102 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q99 (Oom.dot (Int.negSucc 0) q103 (Oom.dot (Int.negSucc 0) q104 Oom.dotZ)))))
                                                 (q105 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q104 Oom.dotZ))) (q106 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                 (Int.negSucc 0) q103 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q99 _ _ _ (@Oom.Order.step _ _ q104 q103 _ _ rfl) rfl) q102) q105 q106
                                               have q109 := Oom.fuse_left _ _ _ _ _ _ q93 q104 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q110 := Oom.fuse_left _ _ _ _ _ _ q109 q103 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q111 := Oom.fuse_cancel _ _ _ _ _ _ q110 q99 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q112 := Oom.fuse_both _ _ _ _ _ _ q111 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q113 := Oom.fuse_both _ _ _ _ _ _ q8 q3 (Int.ofNat 105000000000000000000000000000000000000) (Int.negSucc 103999999999999999999999999999999999999)
                                                 (Int.ofNat 1000000000000000000000000000000000000) rfl
                                               have q114 := Oom.fuse_left _ _ _ _ _ _ q113 q104 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q115 := Oom.fuse_cancel _ _ _ _ _ _ q114 q103 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q116 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q118 := Oom.L c.s
                                               have q120 := fun (q117 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q104 (Oom.dot (Int.negSucc 0) q118 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Focus.d_low c f)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q118 q104 _ _ rfl) q117)
                                               have q121 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                               have q122 := Oom.fuse_left _ _ _ _ _ _ q121 q118 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q123 := Oom.fuse_cancel _ _ _ _ _ _ q122 q104 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q126 := Oom.L (2 ^ c.S)
                                               have q128 := fun (q125 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q118 (Oom.dot (Int.negSucc 0) q126 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                 (Oom.eq_bwd _ _ (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q126 q118 _ _ rfl) q125)
                                               let q130 := Oom.V (shield 1000000000000000000 * c.dS)
                                               have q132 := fun (q129 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q130 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q130 _ _ _ rfl) q129)
                                               have q133 := Oom.fuse_right _ _ _ _ _ _ q33 q3 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                               have q134 := Oom.fuse_left _ _ _ _ _ _ q133 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                               have q135 := Oom.fuse_cancel _ _ _ _ _ _ q134 q130 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q136 := Oom.fuse_both _ _ _ _ _ _ q135 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q138 := Oom.V (shield 1000000000000000000 * c.R)
                                               have q140 := fun (q137 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q138 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q138 _ _ _ rfl) q137)
                                               have q141 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                               have q142 := Oom.fuse_left _ _ _ _ _ _ q141 q138 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q143 := Oom.fuse_cancel _ _ _ _ _ _ q142 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q144 := Oom.fuse_both _ _ _ _ _ _ q143 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q145 := Oom.fuse_cancel _ _ _ _ _ _ q8 q3 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                               have q146 := Oom.fuse_cancel _ _ _ _ _ _ q145 q138 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q147 := Oom.fuse_both _ _ _ _ _ _ q146 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q148 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q138 (Oom.dot (Int.negSucc 999999999999999999) q3 Oom.dotZ)))
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                               have q149 := Oom.fuse_pos _ _ _ _ _ _ q147 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q148
                                               have q150 := Oom.fuse_neg _ _ _ _ _ _ q144 rfl rfl rfl false false q149
                                               have q151 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q140 q150)
                                               have q152 := Oom.fuse_cancel _ _ _ _ _ _ q145 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q153 := Oom.fuse_both _ _ _ _ _ _ q152 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q154 := Oom.fuse_pos _ _ _ _ _ _ q153 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q151
                                               have q155 := Oom.fuse_neg _ _ _ _ _ _ q136 rfl rfl rfl false false q154
                                               have q156 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q130 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q155
                                               have q157 := Oom.fuse_cancel _ _ _ _ _ _ q8 q3 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                               have q158 := Oom.fuse_cancel _ _ _ _ _ _ q157 q130 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q160 := Oom.fuse_pos _ _ _ _ _ _ q159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q156)
                                               have q161 := Oom.fuse_left _ _ _ _ _ _ q121 q130 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q162 := Oom.fuse_cancel _ _ _ _ _ _ q161 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q163 := Oom.fuse_both _ _ _ _ _ _ q162 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q164 := Oom.fuse_neg _ _ _ _ _ _ q163 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q160
                                               have q165 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q132 q164)
                                               have q166 := Oom.fuse_cancel _ _ _ _ _ _ q157 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q168 := Oom.fuse_pos _ _ _ _ _ _ q167 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q165
                                               have q169 := Oom.fuse_left _ _ _ _ _ _ q121 (Oom.V c.S) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q170 := Oom.fuse_cancel _ _ _ _ _ _ q169 q126 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q171 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q172 := Oom.fuse_neg _ _ _ _ _ _ q171 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q168
                                               have q173 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q126 (Oom.dot (Int.negSucc 0) (Oom.V c.S) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _
                                                 (@Eq.refl ℕ (2 ^ c.S))) q172
                                               have q174 := Oom.fuse_cancel _ _ _ _ _ _ q157 q126 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q175 := Oom.fuse_both _ _ _ _ _ _ q174 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q176 := Oom.fuse_pos _ _ _ _ _ _ q175 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q173)
                                               have q177 := Oom.fuse_left _ _ _ _ _ _ q121 q126 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q178 := Oom.fuse_cancel _ _ _ _ _ _ q177 q118 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q179 := Oom.fuse_both _ _ _ _ _ _ q178 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q180 := Oom.fuse_neg _ _ _ _ _ _ q179 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q176
                                               have q181 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q128 q180)
                                               have q182 := Oom.fuse_cancel _ _ _ _ _ _ q157 q118 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q183 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q184 := Oom.fuse_pos _ _ _ _ _ _ q183 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q181
                                               have q185 := Oom.fuse_neg _ _ _ _ _ _ q124 rfl rfl rfl false false q184
                                               have q186 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q120 q185)
                                               have q187 := Oom.fuse_cancel _ _ _ _ _ _ q157 q104 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q188 := Oom.fuse_both _ _ _ _ _ _ q187 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q189 := Oom.fuse_pos _ _ _ _ _ _ q188 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q186
                                               have q190 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q98) _ (shield_eq 104) (@Eq.refl Bool true)
                                               have q191 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 104)
                                               have q192 := Oom.fuse_right _ _ _ _ _ _ q191 q3 (Int.negSucc 103999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                               have q193 := Oom.fuse_left _ _ _ _ _ _ q192 q118 (Int.negSucc 103) (Int.negSucc 0) rfl
                                               have q194 := Oom.fuse_cancel _ _ _ _ _ _ q193 q103 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q195 := Oom.fuse_both _ _ _ _ _ _ q194 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q196 := Oom.fuse_neg _ _ _ _ _ _ q195 rfl rfl rfl false false q184
                                               have q197 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q103 (Oom.dot (Int.negSucc 103) q118 Oom.dotZ)))) _ q190 q196
                                               have q198 := Oom.fuse_pos _ _ _ _ _ _ q116 rfl rfl rfl true _ q189 (Oom.FM.Forward.toHolds _ _ q197)
                                               have q199 := Oom.fuse_neg _ _ _ _ _ _ q112 rfl rfl rfl false false q198
                                               have q200 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                               have q201 := Oom.fuse_cancel _ _ _ _ _ _ q200 q3 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q202 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                               have q203 := Oom.fuse_both _ _ _ _ _ _ q201 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q202
                                               have q204 := Oom.fuse_pos _ _ _ _ _ _ q203 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q84
                                               have q205 := Oom.fuse_right _ _ _ _ _ _ q8 q3 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                               have q206 := Oom.fuse_cancel _ _ _ _ _ _ q205 q104 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q207 := Oom.fuse_both _ _ _ _ _ _ q206 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q208 := Oom.fuse_pos _ _ _ _ _ _ q207 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q204 q186
                                               let q209 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q99 (Oom.dot (Int.negSucc 104999999999999999999999999999999999999) q3 Oom.dotZ))
                                               have q210 := Oom.FM.Forward.constImp (Oom.Miss false q209) _ q208
                                               have q211 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000)
                                                 (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                               have q212 := Oom.fuse_cancel _ _ _ _ _ _ q211 q3 (Int.negSucc 103999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q213 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                               have q214 := Oom.fuse_both _ _ _ _ _ _ q212 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q213
                                               have q215 := Oom.fuse_pos _ _ _ _ _ _ q214 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q84
                                               have q216 := Oom.fuse_right _ _ _ _ _ _ q8 q3 (Int.negSucc 103999999999999999999999999999999999999) (Int.negSucc 103999999999999999999999999999999999999) rfl
                                               have q217 := Oom.fuse_cancel _ _ _ _ _ _ q216 q103 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q218 := Oom.fuse_both _ _ _ _ _ _ q217 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q219 := Oom.fuse_pos _ _ _ _ _ _ q218 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q215 (Oom.FM.Forward.toHolds _ _ q197)
                                               have q220 := Oom.FM.Forward.constImp (Oom.Miss false q209) _ q219
                                               have q221 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q108 q199 q210 q220)
                                               have q222 := Oom.fuse_cancel _ _ _ _ _ _ q8 q3 (Int.ofNat 105000000000000000000000000000000000000) (Int.negSucc 104999999999999999999999999999999999999) rfl
                                               have q223 := Oom.fuse_cancel _ _ _ _ _ _ q222 q99 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q224 := Oom.fuse_both _ _ _ _ _ _ q223 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q225 := Oom.fuse_pos _ _ _ _ _ _ q224 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q221
                                               have q226 := Oom.fuse_left _ _ _ _ _ _ q93 q99 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q227 := Oom.fuse_cancel _ _ _ _ _ _ q226 (Oom.L f.w) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q228 := Oom.fuse_both _ _ _ _ _ _ q227 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q229 := Oom.fuse_neg _ _ _ _ _ _ q228 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q225
                                               have q230 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q101 q229)
                                               have q231 := Oom.fuse_cancel _ _ _ _ _ _ q222 (Oom.L f.w) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q232 := Oom.fuse_both _ _ _ _ _ _ q231 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q233 := Oom.fuse_pos _ _ _ _ _ _ q232 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q230
                                               have q234 := Oom.fuse_neg _ _ _ _ _ _ q96 rfl rfl rfl true true q233
                                               have q238 := fun (q1 : Nat.lt f.w g.B₁) => have q92 := (fun (q90 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L g.B₁) (Oom.dot (Int.negSucc 0)
                                                 (Oom.L f.w) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q90) :); have q235 := (Oom.FM.Forward.toHolds _ _
                                                 (Oom.FM.Forward.lift1 _ _ q92 q234) :); have q236 := (Oom.fuse_pos _ _ _ _ _ _ q28 rfl rfl rfl false _ q89 q235 :);
                                                 (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L g.B₁) (Oom.dot (Int.ofNat 1) (Oom.L c.r) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                    (@B₁_small c g)) q24 q236 :)
                                               exact Nat.le_of_not_gt q238)
  have b₂ : (g.B₂ : ℝ) ≤ f.w := by norm_cast; (set_option backward.isDefEq.respectTransparency false in
                                               have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                               let q3 := Oom.V c.dS
                                               have q4 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q5 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q6 := Oom.fuse_cancel _ _ _ _ _ _ q5 (Oom.L g.B₂) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q7 := Oom.fuse_both _ _ _ _ _ _ q6 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                               have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q10 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L c.S) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q11 := Oom.fuse_both _ _ _ _ _ _ q10 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q12 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.S_eq c))
                                               let q13 := Oom.L (2 ^ c.dS)
                                               have q14 := Oom.fuse_left _ _ _ _ _ _ q4 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.L c.S) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q17 := Oom.fuse_cancel _ _ _ _ _ _ q9 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q19 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q13 (Oom.dot (Int.ofNat 1) q3 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dS)))
                                               have q20 := Oom.fuse_pos _ _ _ _ _ _ q18 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q19
                                               have q21 := Oom.fuse_neg _ _ _ _ _ _ q16 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q20
                                               have q22 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.S) (Oom.dot (Int.ofNat 1) q13 Oom.dotZ)))) _ q12 q21
                                               have q23 := Oom.fuse_pos _ _ _ _ _ _ q11 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q22)
                                               have q24 := Oom.fuse_neg _ _ _ _ _ _ q7 rfl rfl rfl false false q23
                                               have q25 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104999999999999999999)
                                               have q26 := Oom.fuse_both _ _ _ _ _ _ q25 q3 (Int.ofNat 1) (Int.negSucc 104999999999999999999) (Int.negSucc 0) rfl
                                               have q27 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.L g.B₂) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q28 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q30 := Oom.V (shield 1000000000000000000 * c.R)
                                               have q32 := fun (q29 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3 (Oom.dot (Int.negSucc 0) q30 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q30 q3 _ _ rfl) q29)
                                               have q33 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                               have q34 := Oom.fuse_left _ _ _ _ _ _ q33 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                               have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 q30 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q36 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                               have q37 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q36
                                               let q39 := Oom.V (shield 1000000000000000000 * c.R0)
                                               have q41 := fun (q38 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q39 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q39 _ _ _ rfl) q38)
                                               have q42 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                               let q45 := Oom.V (shield 1000000000000000000 * c.M)
                                               have q47 := fun (q44 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q45 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q45 _ _ _ rfl) q44)
                                               have q48 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                               have q52 := fun (q50 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) =>
                                                 Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q50)
                                               have q53 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                               have q54 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q53)
                                               have q55 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                               have q57 := Oom.fuse_pos _ _ _ _ _ _ q56 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q54
                                               have q58 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q59 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                               have q61 := Oom.fuse_neg _ _ _ _ _ _ q60 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q57
                                               have q62 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q52 q61)
                                               have q63 := Oom.fuse_pos _ _ _ _ _ _ q49 rfl rfl rfl true _ Oom.miss_zero q62
                                               have q64 := Oom.fuse_left _ _ _ _ _ _ q33 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                               have q65 := Oom.fuse_cancel _ _ _ _ _ _ q64 q45 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q66 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                               have q67 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q66
                                               have q68 := Oom.fuse_neg _ _ _ _ _ _ q67 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q63
                                               have q69 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q45 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q68
                                               have q70 := Oom.fuse_cancel _ _ _ _ _ _ q8 q45 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                               have q72 := Oom.fuse_pos _ _ _ _ _ _ q71 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q69)
                                               have q73 := Oom.fuse_left _ _ _ _ _ _ q2 q45 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q74 := Oom.fuse_cancel _ _ _ _ _ _ q73 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q66
                                               have q76 := Oom.fuse_neg _ _ _ _ _ _ q75 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q72
                                               have q77 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q47 q76)
                                               have q78 := Oom.fuse_pos _ _ _ _ _ _ q43 rfl rfl rfl true _ Oom.miss_zero q77
                                               have q79 := Oom.fuse_left _ _ _ _ _ _ q33 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                               have q80 := Oom.fuse_cancel _ _ _ _ _ _ q79 q39 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q81 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                               have q82 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q81
                                               have q83 := Oom.fuse_neg _ _ _ _ _ _ q82 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q78
                                               have q84 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q39 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q83
                                               have q85 := Oom.fuse_cancel _ _ _ _ _ _ q8 q39 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                 (Int.ofNat 0) rfl
                                               have q87 := Oom.fuse_pos _ _ _ _ _ _ q86 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q84)
                                               have q88 := Oom.fuse_left _ _ _ _ _ _ q2 q39 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q89 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q90 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q81
                                               have q91 := Oom.fuse_neg _ _ _ _ _ _ q90 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q87
                                               have q92 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q41 q91)
                                               have q93 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q94 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                 (Int.ofNat 0) rfl
                                               have q95 := Oom.fuse_pos _ _ _ _ _ _ q94 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q92
                                               have q96 := Oom.fuse_neg _ _ _ _ _ _ q37 rfl rfl rfl false false q95
                                               have q97 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q30 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q96
                                               have q98 := Oom.fuse_cancel _ _ _ _ _ _ q8 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q99 := Oom.fuse_both _ _ _ _ _ _ q98 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                               have q100 := Oom.fuse_pos _ _ _ _ _ _ q99 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q97)
                                               have q101 := Oom.fuse_left _ _ _ _ _ _ q2 q30 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q102 := Oom.fuse_cancel _ _ _ _ _ _ q101 q3 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q103 := Oom.fuse_both _ _ _ _ _ _ q102 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q36
                                               have q104 := Oom.fuse_neg _ _ _ _ _ _ q103 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q100
                                               have q105 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q32 q104)
                                               have q106 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                               have q107 := Oom.fuse_cancel _ _ _ _ _ _ q106 q3 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q108 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                               have q109 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q108
                                               have q110 := Oom.fuse_pos _ _ _ _ _ _ q109 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q105
                                               have q114 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 104999999999999999999) (Int.ofNat 105000000000000000000) rfl
                                               have q115 := Oom.fuse_left _ _ _ _ _ _ q114 (Oom.L f.w) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q116 := Oom.fuse_cancel _ _ _ _ _ _ q115 (Oom.L g.B₂) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q117 := Oom.fuse_both _ _ _ _ _ _ q116 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q119 := c.s ^ shield 104
                                               let q120 := Oom.L (f.d * q119)
                                               have q122 := fun (q118 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L f.w) (Oom.dot (Int.negSucc 0) q120 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _
                                                 (@Oom.eq_bwd _ _ (@Focus.w_eq c f))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q120 _ _ _ rfl) q118)
                                               let q124 := Oom.L q119
                                               let q125 := Oom.L f.d
                                               have q129 := fun (q123 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q120 (Oom.dot (Int.negSucc 0) q124 (Oom.dot (Int.negSucc 0) q125 Oom.dotZ)))))
                                                 (q126 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q125 Oom.dotZ))) (q127 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                 (Int.negSucc 0) q124 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q120 _ _ _ (@Oom.Order.step _ _ q125 q124 _ _ rfl) rfl) q123) q126 q127
                                               have q130 := Oom.fuse_left _ _ _ _ _ _ q114 q125 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q131 := Oom.fuse_left _ _ _ _ _ _ q130 q124 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q132 := Oom.fuse_cancel _ _ _ _ _ _ q131 q120 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q133 := Oom.fuse_both _ _ _ _ _ _ q132 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q134 := Oom.fuse_both _ _ _ _ _ _ q8 q3 (Int.ofNat 105000000000000000000) (Int.negSucc 103999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                               have q135 := Oom.fuse_left _ _ _ _ _ _ q134 q125 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q136 := Oom.fuse_cancel _ _ _ _ _ _ q135 q124 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q137 := Oom.fuse_both _ _ _ _ _ _ q136 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q139 := Oom.L c.s
                                               have q141 := fun (q138 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q125 (Oom.dot (Int.negSucc 0) q139 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Focus.d_low c f)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q139 q125 _ _ rfl) q138)
                                               have q142 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                               have q143 := Oom.fuse_left _ _ _ _ _ _ q142 q139 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q144 := Oom.fuse_cancel _ _ _ _ _ _ q143 q125 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q145 := Oom.fuse_both _ _ _ _ _ _ q144 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q147 := Oom.L (2 ^ c.S)
                                               have q149 := fun (q146 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q139 (Oom.dot (Int.negSucc 0) q147 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                 (Oom.eq_bwd _ _ (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q147 q139 _ _ rfl) q146)
                                               let q151 := Oom.V (shield 1000000000000000000 * c.dS)
                                               have q153 := fun (q150 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q151 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q151 _ _ _ rfl) q150)
                                               have q154 := Oom.fuse_cancel _ _ _ _ _ _ q8 q3 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                               have q155 := Oom.fuse_cancel _ _ _ _ _ _ q154 q151 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q156 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q157 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q151 (Oom.dot (Int.negSucc 999999999999999999) q3 Oom.dotZ)))
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                               have q158 := Oom.fuse_pos _ _ _ _ _ _ q156 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q157
                                               have q159 := Oom.fuse_left _ _ _ _ _ _ q142 q151 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q160 := Oom.fuse_cancel _ _ _ _ _ _ q159 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q161 := Oom.fuse_both _ _ _ _ _ _ q160 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q162 := Oom.fuse_neg _ _ _ _ _ _ q161 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q158
                                               have q163 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q153 q162)
                                               have q164 := Oom.fuse_cancel _ _ _ _ _ _ q154 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q165 := Oom.fuse_both _ _ _ _ _ _ q164 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q166 := Oom.fuse_pos _ _ _ _ _ _ q165 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q163
                                               have q167 := Oom.fuse_left _ _ _ _ _ _ q142 (Oom.V c.S) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q168 := Oom.fuse_cancel _ _ _ _ _ _ q167 q147 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q169 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q170 := Oom.fuse_neg _ _ _ _ _ _ q169 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q166
                                               have q171 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q147 (Oom.dot (Int.negSucc 0) (Oom.V c.S) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _
                                                 (@Eq.refl ℕ (2 ^ c.S))) q170
                                               have q172 := Oom.fuse_cancel _ _ _ _ _ _ q154 q147 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q173 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q174 := Oom.fuse_pos _ _ _ _ _ _ q173 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q171)
                                               have q175 := Oom.fuse_left _ _ _ _ _ _ q142 q147 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q176 := Oom.fuse_cancel _ _ _ _ _ _ q175 q139 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q177 := Oom.fuse_both _ _ _ _ _ _ q176 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q178 := Oom.fuse_neg _ _ _ _ _ _ q177 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q174
                                               have q179 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q149 q178)
                                               have q180 := Oom.fuse_cancel _ _ _ _ _ _ q154 q139 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q181 := Oom.fuse_both _ _ _ _ _ _ q180 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q182 := Oom.fuse_pos _ _ _ _ _ _ q181 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q179
                                               have q183 := Oom.fuse_neg _ _ _ _ _ _ q145 rfl rfl rfl false false q182
                                               have q184 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q141 q183)
                                               have q185 := Oom.fuse_cancel _ _ _ _ _ _ q154 q125 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q186 := Oom.fuse_both _ _ _ _ _ _ q185 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q187 := Oom.fuse_pos _ _ _ _ _ _ q186 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q184
                                               have q188 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q119) _ (shield_eq 104) (@Eq.refl Bool true)
                                               have q189 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 104)
                                               have q190 := Oom.fuse_right _ _ _ _ _ _ q189 q3 (Int.negSucc 103999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                               have q191 := Oom.fuse_left _ _ _ _ _ _ q190 q139 (Int.negSucc 103) (Int.negSucc 0) rfl
                                               have q192 := Oom.fuse_cancel _ _ _ _ _ _ q191 q124 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q193 := Oom.fuse_both _ _ _ _ _ _ q192 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q194 := Oom.fuse_neg _ _ _ _ _ _ q193 rfl rfl rfl false false q182
                                               have q195 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q124 (Oom.dot (Int.negSucc 103) q139 Oom.dotZ)))) _ q188 q194
                                               have q196 := Oom.fuse_pos _ _ _ _ _ _ q137 rfl rfl rfl true _ q187 (Oom.FM.Forward.toHolds _ _ q195)
                                               have q197 := Oom.fuse_neg _ _ _ _ _ _ q133 rfl rfl rfl false false q196
                                               have q198 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                               have q199 := Oom.fuse_cancel _ _ _ _ _ _ q198 q3 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q200 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                               have q201 := Oom.fuse_both _ _ _ _ _ _ q199 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q200
                                               have q202 := Oom.fuse_pos _ _ _ _ _ _ q201 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q105
                                               have q203 := Oom.fuse_right _ _ _ _ _ _ q8 q3 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                               have q204 := Oom.fuse_cancel _ _ _ _ _ _ q203 q125 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q205 := Oom.fuse_both _ _ _ _ _ _ q204 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q206 := Oom.fuse_pos _ _ _ _ _ _ q205 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q202 q184
                                               let q207 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q120 (Oom.dot (Int.negSucc 104999999999999999999) q3 Oom.dotZ))
                                               have q208 := Oom.FM.Forward.constImp (Oom.Miss false q207) _ q206
                                               have q209 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                               have q210 := Oom.fuse_cancel _ _ _ _ _ _ q209 q3 (Int.negSucc 103999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q211 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                               have q212 := Oom.fuse_both _ _ _ _ _ _ q210 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q211
                                               have q213 := Oom.fuse_pos _ _ _ _ _ _ q212 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q105
                                               have q214 := Oom.fuse_right _ _ _ _ _ _ q8 q3 (Int.negSucc 103999999999999999999) (Int.negSucc 103999999999999999999) rfl
                                               have q215 := Oom.fuse_cancel _ _ _ _ _ _ q214 q124 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q216 := Oom.fuse_both _ _ _ _ _ _ q215 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q217 := Oom.fuse_pos _ _ _ _ _ _ q216 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q213 (Oom.FM.Forward.toHolds _ _ q195)
                                               have q218 := Oom.FM.Forward.constImp (Oom.Miss false q207) _ q217
                                               have q219 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q129 q197 q208 q218)
                                               have q220 := Oom.fuse_cancel _ _ _ _ _ _ q8 q3 (Int.ofNat 105000000000000000000) (Int.negSucc 104999999999999999999) rfl
                                               have q221 := Oom.fuse_cancel _ _ _ _ _ _ q220 q120 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q222 := Oom.fuse_both _ _ _ _ _ _ q221 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q223 := Oom.fuse_pos _ _ _ _ _ _ q222 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q219
                                               have q224 := Oom.fuse_left _ _ _ _ _ _ q114 q120 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q225 := Oom.fuse_cancel _ _ _ _ _ _ q224 (Oom.L f.w) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q226 := Oom.fuse_both _ _ _ _ _ _ q225 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q227 := Oom.fuse_neg _ _ _ _ _ _ q226 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q223
                                               have q228 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q122 q227)
                                               have q229 := Oom.fuse_cancel _ _ _ _ _ _ q220 (Oom.L f.w) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q230 := Oom.fuse_both _ _ _ _ _ _ q229 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q231 := Oom.fuse_pos _ _ _ _ _ _ q230 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q228
                                               have q232 := Oom.fuse_neg _ _ _ _ _ _ q117 rfl rfl rfl true true q231
                                               have q236 := fun (q1 : Nat.lt f.w g.B₂) => have q113 := (fun (q111 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L g.B₂) (Oom.dot (Int.negSucc 0)
                                                 (Oom.L f.w) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q111) :); have q233 := (Oom.FM.Forward.toHolds _ _
                                                 (Oom.FM.Forward.lift1 _ _ q113 q232) :); have q234 := (Oom.fuse_pos _ _ _ _ _ _ q28 rfl rfl rfl false _ q110 q233 :);
                                                 (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L g.B₂) (Oom.dot (Int.ofNat 1) (Oom.L c.S) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                    (@B₂_small c g)) q24 q234 :)
                                               exact Nat.le_of_not_gt q236)
  have s₁ := shrink g f (g.order₁ f).mass (by (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := g.toBase
                                               let q3 := Base.cap q2 * f.w
                                               have q4 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                               let q5 := Oom.V f.bits
                                               have q6 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               let q7 := Oom.V c.S
                                               have q8 := Oom.fuse_right _ _ _ _ _ _ q6 q7 (Int.ofNat 104) (Int.negSucc 103) rfl
                                               let q9 := Oom.L q2.P
                                               have q10 := Oom.fuse_right _ _ _ _ _ _ q8 q9 (Int.ofNat 700) (Int.negSucc 699) rfl
                                               let q11 := Oom.L (f.w * q2.P ^ shield 700)
                                               have q12 := Oom.fuse_left _ _ _ _ _ _ q10 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               let q13 := Oom.L (Request.mass (order₁ g f))
                                               have q14 := Oom.fuse_cancel _ _ _ _ _ _ q12 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q16 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                               have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q18 := Oom.fuse_cancel _ _ _ _ _ _ q17 q7 (Int.negSucc 103) (Int.ofNat 104) rfl
                                               have q19 := Oom.fuse_cancel _ _ _ _ _ _ q18 q9 (Int.negSucc 699) (Int.ofNat 700) rfl
                                               have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               let q23 := Oom.L (q2.P ^ shield 700)
                                               let q24 := Oom.L f.w
                                               have q27 := fun (q22 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q11 (Oom.dot (Int.ofNat 1) q23 (Oom.dot (Int.ofNat 1) q24 Oom.dotZ))))) (q25 : Oom.Miss false
                                                 (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q11 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q11 _ _ _
                                                 (@Oom.Order.step _ _ q24 q23 _ _ rfl) rfl) q22) q25
                                               have q28 := Oom.fuse_left _ _ _ _ _ _ q8 q24 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q29 := Oom.fuse_right _ _ _ _ _ _ q28 q9 (Int.ofNat 700) (Int.negSucc 699) (@Eq.refl ℤ (Int.negSucc 699))
                                               have q30 := Oom.fuse_left _ _ _ _ _ _ q29 q23 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 q11 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q33 := Oom.fuse_left _ _ _ _ _ _ q16 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q34 := Oom.fuse_left _ _ _ _ _ _ q33 q7 (Int.negSucc 103) (Int.negSucc 103) rfl
                                               have q35 := Oom.fuse_left _ _ _ _ _ _ q34 q24 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q36 := Oom.fuse_cancel _ _ _ _ _ _ q35 q9 (Int.negSucc 699) (Int.ofNat 700) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q37 := Oom.fuse_cancel _ _ _ _ _ _ q36 q23 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q38 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               let q40 := c.s ^ shield 104
                                               let q41 := Oom.L (f.d * q40)
                                               let q42 := Oom.L q40
                                               let q43 := Oom.L f.d
                                               let q45 := Oom.dot (Int.negSucc 0) q41 Oom.dotZ
                                               have q47 := fun (q39 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q41 (Oom.dot (Int.ofNat 1) q42 (Oom.dot (Int.ofNat 1) q43 Oom.dotZ))))) (q44 : Oom.Miss false
                                                 (Oom.dot (Int.negSucc 0) Oom.dotU q45)) => And.left (@Oom.Laws.L_mulRow_up _ q40 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q41 _ _ _
                                                 (@Oom.Order.step _ _ q43 q42 _ _ rfl) rfl) q39) q44
                                               have q48 := Oom.fuse_left _ _ _ _ _ _ q8 q43 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q49 := Oom.fuse_left _ _ _ _ _ _ q48 q42 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 q41 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q52 := Oom.fuse_cancel _ _ _ _ _ _ q33 q7 (Int.negSucc 103) (Int.ofNat 104) rfl
                                               have q53 := Oom.fuse_left _ _ _ _ _ _ q52 q43 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q54 := Oom.fuse_cancel _ _ _ _ _ _ q53 q42 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q55 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q56 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Focus.binary c f))
                                               let q57 := Oom.L (2 ^ f.bits)
                                               have q58 := Oom.fuse_left _ _ _ _ _ _ q6 q57 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q59 := Oom.fuse_cancel _ _ _ _ _ _ q58 q43 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q61 := Oom.fuse_cancel _ _ _ _ _ _ q17 q57 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q63 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ f.bits))
                                               have q64 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q57 (Oom.dot (Int.ofNat 1) q5 Oom.dotZ))) q63
                                               have q65 := Oom.fuse_pos _ _ _ _ _ _ q62 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q64
                                               have q66 := Oom.fuse_neg _ _ _ _ _ _ q60 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q65
                                               have q67 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q43 (Oom.dot (Int.ofNat 1) q57 Oom.dotZ)))) _ q56 q66
                                               have q68 := Oom.fuse_cancel _ _ _ _ _ _ q17 q43 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q69 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q70 := Oom.fuse_pos _ _ _ _ _ _ q69 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q67)
                                               have q71 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q40) _ (shield_eq 104) (@Eq.refl Bool true)
                                               have q72 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 104)
                                               have q73 := Oom.fuse_right _ _ _ _ _ _ q72 q7 (Int.ofNat 104) (Int.negSucc 0) rfl
                                               let q74 := Oom.L c.s
                                               have q75 := Oom.fuse_left _ _ _ _ _ _ q73 q74 (Int.ofNat 104) (Int.ofNat 1) rfl
                                               have q76 := Oom.fuse_cancel _ _ _ _ _ _ q75 q42 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q77 := Oom.fuse_both _ _ _ _ _ _ q76 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q78 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
                                               have q79 := Oom.fuse_right _ _ _ _ _ _ q4 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               let q80 := Oom.L (2 ^ c.S)
                                               have q81 := Oom.fuse_left _ _ _ _ _ _ q79 q80 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q84 := Oom.fuse_cancel _ _ _ _ _ _ q16 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 q80 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q87 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q80 (Oom.dot (Int.ofNat 1) q7 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S)))
                                               have q88 := Oom.fuse_pos _ _ _ _ _ _ q86 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q87
                                               have q89 := Oom.fuse_neg _ _ _ _ _ _ q83 rfl rfl rfl false false q88
                                               have q90 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q74 (Oom.dot (Int.ofNat 1) q80 Oom.dotZ)))) _ q78 q89
                                               have q91 := Oom.fuse_cancel _ _ _ _ _ _ q84 q74 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q93 := Oom.fuse_pos _ _ _ _ _ _ q92 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q90)
                                               have q94 := Oom.fuse_neg _ _ _ _ _ _ q77 rfl rfl rfl false false q93
                                               have q95 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104) (Int.ofNat 1)
                                               let q96 := Oom.V c.R0
                                               have q97 := Oom.fuse_right _ _ _ _ _ _ q95 q96 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
                                               have q98 := Oom.fuse_cancel _ _ _ _ _ _ q97 q7 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q99 := Oom.fuse_both _ _ _ _ _ _ q98 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               let q101 := Oom.V (shield 1000000000000000000 * c.M)
                                               have q103 := fun (q100 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q96 (Oom.dot (Int.negSucc 0) q101 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q101 q96 _ _ rfl) q100)
                                               have q104 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                               have q105 := Oom.fuse_left _ _ _ _ _ _ q104 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                               have q106 := Oom.fuse_cancel _ _ _ _ _ _ q105 q101 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q107 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                               have q108 := Oom.fuse_both _ _ _ _ _ _ q106 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q107
                                               have q109 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                               have q113 := fun (q111 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) =>
                                                 Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q111)
                                               have q114 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                               have q115 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q114)
                                               have q116 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q117 := Oom.fuse_both _ _ _ _ _ _ q116 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                               have q118 := Oom.fuse_pos _ _ _ _ _ _ q117 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q115
                                               have q119 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q120 := Oom.fuse_cancel _ _ _ _ _ _ q119 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q121 := Oom.fuse_both _ _ _ _ _ _ q120 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                               have q122 := Oom.fuse_neg _ _ _ _ _ _ q121 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q118
                                               have q123 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q113 q122)
                                               have q124 := Oom.fuse_pos _ _ _ _ _ _ q110 rfl rfl rfl true _ Oom.miss_zero q123
                                               have q125 := Oom.fuse_neg _ _ _ _ _ _ q108 rfl rfl rfl false false q124
                                               have q126 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q101 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q125
                                               have q127 := Oom.fuse_cancel _ _ _ _ _ _ q16 q101 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q128 := Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                               have q129 := Oom.fuse_pos _ _ _ _ _ _ q128 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q126)
                                               have q130 := Oom.fuse_left _ _ _ _ _ _ q4 q101 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q131 := Oom.fuse_cancel _ _ _ _ _ _ q130 q96 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q132 := Oom.fuse_both _ _ _ _ _ _ q131 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q107
                                               have q133 := Oom.fuse_neg _ _ _ _ _ _ q132 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q129
                                               have q134 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q103 q133)
                                               have q135 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000)
                                                 (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                               have q136 := Oom.fuse_cancel _ _ _ _ _ _ q135 q96 (Int.negSucc 103999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q137 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                               have q138 := Oom.fuse_both _ _ _ _ _ _ q136 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q137
                                               have q139 := Oom.fuse_pos _ _ _ _ _ _ q138 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q134
                                               let q141 := Oom.V (shield 1000000000000000000 * c.dS)
                                               have q143 := fun (q140 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 (Oom.dot (Int.negSucc 0) q141 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q141 q7 _ _ rfl) q140)
                                               have q144 := Oom.fuse_right _ _ _ _ _ _ q4 q96 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                               have q145 := Oom.fuse_left _ _ _ _ _ _ q144 q141 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q146 := Oom.fuse_cancel _ _ _ _ _ _ q145 q7 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q147 := Oom.fuse_both _ _ _ _ _ _ q146 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q148 := Oom.fuse_right _ _ _ _ _ _ q104 q96 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                               have q149 := Oom.fuse_left _ _ _ _ _ _ q148 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                               have q150 := Oom.fuse_cancel _ _ _ _ _ _ q149 q141 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q151 := Oom.fuse_both _ _ _ _ _ _ q150 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q153 := Oom.V (shield 1000000000000000000 * c.R)
                                               have q155 := fun (q152 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q153 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q153 _ _ _ rfl) q152)
                                               have q156 := Oom.fuse_right _ _ _ _ _ _ q4 q96 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                               have q157 := Oom.fuse_left _ _ _ _ _ _ q156 q153 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q158 := Oom.fuse_cancel _ _ _ _ _ _ q157 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q160 := Oom.fuse_right _ _ _ _ _ _ q104 q96 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                               have q161 := Oom.fuse_left _ _ _ _ _ _ q160 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                               have q162 := Oom.fuse_cancel _ _ _ _ _ _ q161 q153 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q163 := Oom.fuse_both _ _ _ _ _ _ q162 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q165 := Oom.V (shield 1000000000000000000 * c.R0)
                                               have q167 := fun (q164 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q165 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q165 _ _ _ rfl) q164)
                                               have q168 := Oom.fuse_right _ _ _ _ _ _ q4 q96 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                               have q169 := Oom.fuse_left _ _ _ _ _ _ q168 q165 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q170 := Oom.fuse_cancel _ _ _ _ _ _ q169 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q171 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q172 := Oom.fuse_cancel _ _ _ _ _ _ q16 q96 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                               have q173 := Oom.fuse_cancel _ _ _ _ _ _ q172 q165 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q174 := Oom.fuse_both _ _ _ _ _ _ q173 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q175 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q165 (Oom.dot (Int.negSucc 999999999999999999) q96 Oom.dotZ)))
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                               have q176 := Oom.fuse_pos _ _ _ _ _ _ q174 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q175
                                               have q177 := Oom.fuse_neg _ _ _ _ _ _ q171 rfl rfl rfl false false q176
                                               have q178 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q167 q177)
                                               have q179 := Oom.fuse_cancel _ _ _ _ _ _ q172 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q180 := Oom.fuse_both _ _ _ _ _ _ q179 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q181 := Oom.fuse_pos _ _ _ _ _ _ q180 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q178
                                               have q182 := Oom.fuse_neg _ _ _ _ _ _ q163 rfl rfl rfl false false q181
                                               have q183 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q153 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q182
                                               have q184 := Oom.fuse_cancel _ _ _ _ _ _ q16 q96 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                               have q185 := Oom.fuse_cancel _ _ _ _ _ _ q184 q153 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q186 := Oom.fuse_both _ _ _ _ _ _ q185 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q187 := Oom.fuse_pos _ _ _ _ _ _ q186 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q183)
                                               have q188 := Oom.fuse_neg _ _ _ _ _ _ q159 rfl rfl rfl false false q187
                                               have q189 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q155 q188)
                                               have q190 := Oom.fuse_cancel _ _ _ _ _ _ q184 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q191 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q192 := Oom.fuse_pos _ _ _ _ _ _ q191 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q189
                                               have q193 := Oom.fuse_neg _ _ _ _ _ _ q151 rfl rfl rfl false false q192
                                               have q194 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q141 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q193
                                               have q195 := Oom.fuse_cancel _ _ _ _ _ _ q16 q96 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                               have q196 := Oom.fuse_cancel _ _ _ _ _ _ q195 q141 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q197 := Oom.fuse_both _ _ _ _ _ _ q196 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q198 := Oom.fuse_pos _ _ _ _ _ _ q197 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q194)
                                               have q199 := Oom.fuse_neg _ _ _ _ _ _ q147 rfl rfl rfl false false q198
                                               have q200 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q143 q199)
                                               have q201 := Oom.fuse_pos _ _ _ _ _ _ q99 rfl rfl rfl true _ q139 q200
                                               have q202 := Oom.fuse_right _ _ _ _ _ _ q4 q7 (Int.ofNat 104) (Int.negSucc 103) rfl
                                               have q203 := Oom.fuse_cancel _ _ _ _ _ _ q202 q42 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q204 := Oom.fuse_both _ _ _ _ _ _ q203 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q205 := Oom.fuse_neg _ _ _ _ _ _ q204 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q201
                                               let q206 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q42 Oom.dotZ)
                                               have q207 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q42 (Oom.dot (Int.ofNat 104) q74 Oom.dotZ)))) (Oom.Miss false q206) _ q71 q94 q205
                                               have q208 := Oom.fuse_pos _ _ _ _ _ _ q55 rfl rfl rfl true _ q70 (Oom.FM.Forward.toHolds _ _ q207)
                                               have q209 := Oom.fuse_neg _ _ _ _ _ _ q51 rfl rfl rfl false false q208
                                               have q210 := Oom.fuse_left _ _ _ _ _ _ q95 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q211 := Oom.fuse_right _ _ _ _ _ _ q210 q96 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
                                               have q212 := Oom.fuse_cancel _ _ _ _ _ _ q211 q7 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q213 := Oom.fuse_both _ _ _ _ _ _ q212 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q214 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                               have q215 := Oom.fuse_left _ _ _ _ _ _ q214 q5 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q216 := Oom.fuse_cancel _ _ _ _ _ _ q215 q96 (Int.negSucc 103999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q217 := Oom.fuse_both _ _ _ _ _ _ q216 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999)
                                                 (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q137
                                               have q218 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                               have q219 := Oom.fuse_cancel _ _ _ _ _ _ q218 q5 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q220 := Oom.fuse_both _ _ _ _ _ _ q219 Oom.dotU (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 0)
                                                 (Int.negSucc 0) q137
                                               have q221 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor f.bits)
                                               have q222 := Oom.fuse_pos _ _ _ _ _ _ q220 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q221
                                               have q223 := Oom.fuse_pos _ _ _ _ _ _ q217 rfl rfl rfl true _ q222 q134
                                               have q224 := Oom.fuse_pos _ _ _ _ _ _ q213 rfl rfl rfl true _ q223 q200
                                               have q225 := Oom.fuse_cancel _ _ _ _ _ _ q8 q41 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q226 := Oom.fuse_both _ _ _ _ _ _ q225 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q227 := Oom.fuse_neg _ _ _ _ _ _ q226 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q224
                                               have q228 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q47 q209 q227)
                                               have q229 := Oom.fuse_cancel _ _ _ _ _ _ q18 q41 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q230 := Oom.fuse_both _ _ _ _ _ _ q229 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q231 := Oom.fuse_pos _ _ _ _ _ _ q230 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q228
                                               have q232 := Oom.fuse_left _ _ _ _ _ _ q8 q41 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q233 := Oom.fuse_cancel _ _ _ _ _ _ q232 q24 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q234 := Oom.fuse_both _ _ _ _ _ _ q233 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q235 := Oom.fuse_neg _ _ _ _ _ _ q234 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q231
                                               have q236 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q24 (Oom.dot (Int.ofNat 1) q41 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _
                                                 (@Focus.w_eq c f))) q235
                                               have q237 := Oom.fuse_cancel _ _ _ _ _ _ q18 q24 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q238 := Oom.fuse_both _ _ _ _ _ _ q237 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q239 := Oom.fuse_pos _ _ _ _ _ _ q238 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q236)
                                               have q242 := fun (q240 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q9 (Oom.dot (Int.negSucc 0) (Oom.L 1024) Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                 (@Base.P_min c.k c.M q2) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q9 _ _ rfl) q240)
                                               have q243 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L 1024) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q244 := Oom.fuse_cancel _ _ _ _ _ _ q243 q9 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q245 := Oom.fuse_both _ _ _ _ _ _ q244 Oom.dotU (Int.ofNat 0) (Int.negSucc 9) (Int.ofNat 10) rfl
                                               have q246 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L 1024) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q247 := Oom.fuse_both _ _ _ _ _ _ q246 Oom.dotU (Int.ofNat 10) (Int.negSucc 9) (Int.ofNat 0) rfl
                                               have q248 := Oom.fuse_pos _ _ _ _ _ _ q247 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1024 rfl 10 (@Eq.refl Bool true)))
                                               have q249 := Oom.fuse_neg _ _ _ _ _ _ q245 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q248
                                               have q250 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q242 q249)
                                               have q251 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 700) (Int.ofNat 7001)
                                               have q252 := Oom.fuse_cancel _ _ _ _ _ _ q251 q9 (Int.negSucc 699) (Int.ofNat 1) rfl
                                               have q253 := Oom.fuse_both _ _ _ _ _ _ q252 Oom.dotU (Int.negSucc 0) (Int.negSucc 9) (Int.negSucc 0) rfl
                                               have q254 := Oom.fuse_pos _ _ _ _ _ _ q253 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q250
                                               have q255 := Oom.fuse_right _ _ _ _ _ _ q4 q9 (Int.ofNat 700) (Int.negSucc 699) rfl
                                               have q256 := Oom.fuse_cancel _ _ _ _ _ _ q255 q23 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q257 := Oom.fuse_both _ _ _ _ _ _ q256 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q258 := Oom.fuse_neg _ _ _ _ _ _ q257 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q254
                                               have q259 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q23 (Oom.dot (Int.ofNat 700) q9 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q23 Oom.dotZ))) _ (@Oom.Laws.L_powRow_up _ _ _ rfl 700 (@shield_eq _) (@Eq.refl Bool true)) (@Oom.FM.Forward.trivialImp _) q258
                                               have q260 := Oom.fuse_pos _ _ _ _ _ _ q38 rfl rfl rfl true _ q239 (Oom.FM.Forward.toHolds _ _ q259)
                                               have q261 := Oom.fuse_neg _ _ _ _ _ _ q32 rfl rfl rfl false false q260
                                               have q262 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 700) (Int.ofNat 1)
                                               have q263 := Oom.fuse_left _ _ _ _ _ _ q262 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q264 := Oom.fuse_left _ _ _ _ _ _ q263 q7 (Int.negSucc 103) (Int.negSucc 103) rfl
                                               have q265 := Oom.fuse_cancel _ _ _ _ _ _ q264 q9 (Int.negSucc 699) (Int.ofNat 1) rfl
                                               have q266 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.negSucc 0) (Int.negSucc 9) (Int.negSucc 7000) rfl
                                               have q267 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000007001)
                                               have q268 := Oom.fuse_cancel _ _ _ _ _ _ q267 q5 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q269 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000007000)
                                               have q270 := Oom.fuse_both _ _ _ _ _ _ q268 Oom.dotU (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000007000) (Int.ofNat 0)
                                                 (Int.negSucc 0) q269
                                               have q271 := Oom.fuse_pos _ _ _ _ _ _ q270 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q221
                                               have q272 := Oom.fuse_both _ _ _ _ _ _ q216 Oom.dotU (Int.negSucc 7000) (Int.negSucc 999999999999999999999999999999999999)
                                                 (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000007000) rfl
                                               have q273 := Oom.fuse_pos _ _ _ _ _ _ q272 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q271 q134
                                               have q274 := Oom.fuse_both _ _ _ _ _ _ q212 Oom.dotU (Int.negSucc 7000) (Int.ofNat 0) (Int.negSucc 7000) rfl
                                               have q275 := Oom.fuse_pos _ _ _ _ _ _ q274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q273 q200
                                               have q276 := Oom.fuse_pos _ _ _ _ _ _ q266 rfl rfl rfl true _ q275 q250
                                               have q277 := Oom.fuse_cancel _ _ _ _ _ _ q10 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q278 := Oom.fuse_both _ _ _ _ _ _ q277 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q279 := Oom.fuse_neg _ _ _ _ _ _ q278 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q276
                                               have q280 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q27 q261 q279)
                                               have q281 := Oom.fuse_pos _ _ _ _ _ _ q21 rfl rfl rfl true _ Oom.miss_zero q280
                                               have q282 := Oom.fuse_neg _ _ _ _ _ _ q15 rfl rfl rfl false false q281
                                               have q283 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 300)
                                               have q284 := Oom.fuse_cancel _ _ _ _ _ _ q283 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q285 := Oom.fuse_cancel _ _ _ _ _ _ q284 q7 (Int.ofNat 104) (Int.negSucc 103) rfl
                                               have q286 := Oom.fuse_both _ _ _ _ _ _ q285 q9 (Int.ofNat 700) (Int.negSucc 999) (Int.negSucc 0) rfl
                                               have q287 := Oom.fuse_cancel _ _ _ _ _ _ q286 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q288 := Oom.fuse_both _ _ _ _ _ _ q287 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q289 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 10)
                                               have q290 := Oom.fuse_cancel _ _ _ _ _ _ q289 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q291 := Oom.fuse_both _ _ _ _ _ _ q290 Oom.dotU (Int.ofNat 0) (Int.negSucc 9) (Int.negSucc 0) rfl
                                               have q292 := Oom.fuse_pos _ _ _ _ _ _ q291 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q250
                                               let q294 := Oom.L q3
                                               have q297 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q298 := Oom.fuse_right _ _ _ _ _ _ q297 q7 (Int.negSucc 103) (Int.ofNat 104) rfl
                                               have q299 := Oom.fuse_right _ _ _ _ _ _ q298 q9 (Int.negSucc 999) (Int.ofNat 1000) rfl
                                               have q300 := Oom.fuse_left _ _ _ _ _ _ q299 q294 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q301 := Oom.fuse_cancel _ _ _ _ _ _ q300 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q302 := Oom.fuse_both _ _ _ _ _ _ q301 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q303 := Oom.fuse_cancel _ _ _ _ _ _ q16 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q304 := Oom.fuse_cancel _ _ _ _ _ _ q303 q7 (Int.ofNat 104) (Int.negSucc 103) rfl
                                               have q305 := Oom.fuse_cancel _ _ _ _ _ _ q304 q9 (Int.ofNat 1000) (Int.negSucc 999) rfl
                                               have q306 := Oom.fuse_cancel _ _ _ _ _ _ q305 q294 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q307 := Oom.fuse_both _ _ _ _ _ _ q306 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q308 := Oom.fuse_left _ _ _ _ _ _ q298 q24 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q309 := Oom.fuse_right _ _ _ _ _ _ q308 q9 (Int.negSucc 999) (Int.ofNat 1000) (@Eq.refl ℤ (Int.ofNat 1000))
                                               let q310 := Oom.L (Base.cap q2)
                                               have q311 := Oom.fuse_left _ _ _ _ _ _ q309 q310 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q312 := Oom.fuse_cancel _ _ _ _ _ _ q311 q294 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q313 := Oom.fuse_both _ _ _ _ _ _ q312 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q314 := Oom.fuse_left _ _ _ _ _ _ q16 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q315 := Oom.fuse_left _ _ _ _ _ _ q314 q7 (Int.ofNat 104) (Int.ofNat 104) rfl
                                               have q316 := Oom.fuse_left _ _ _ _ _ _ q315 q24 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q317 := Oom.fuse_cancel _ _ _ _ _ _ q316 q9 (Int.ofNat 1000) (Int.negSucc 999) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q318 := Oom.fuse_cancel _ _ _ _ _ _ q317 q310 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q319 := Oom.fuse_both _ _ _ _ _ _ q318 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q322 := fun (q320 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q24 q45))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (@Focus.w_eq c f)))
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q41 q24 _ q45 rfl) q320)
                                               have q327 := fun (q323 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q41 (Oom.dot (Int.negSucc 0) q42 (Oom.dot (Int.negSucc 0) q43 Oom.dotZ))))) (q324 : Oom.Miss false
                                                 (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q43 Oom.dotZ))) (q325 : Oom.Miss false q206) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _
                                                 (@Oom.Order.ins _ q41 _ _ _ (@Oom.Order.step _ _ q43 q42 _ _ rfl) rfl) q323) q324 q325
                                               have q328 := Oom.fuse_left _ _ _ _ _ _ q298 q43 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q329 := Oom.fuse_left _ _ _ _ _ _ q328 q42 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q330 := Oom.fuse_cancel _ _ _ _ _ _ q329 q41 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q331 := Oom.fuse_both _ _ _ _ _ _ q330 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q332 := Oom.fuse_cancel _ _ _ _ _ _ q314 q7 (Int.ofNat 104) (Int.negSucc 103) rfl
                                               have q333 := Oom.fuse_left _ _ _ _ _ _ q332 q43 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q334 := Oom.fuse_cancel _ _ _ _ _ _ q333 q42 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q335 := Oom.fuse_both _ _ _ _ _ _ q334 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q337 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.binary c f))
                                               have q339 := fun (q336 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q43 (Oom.dot (Int.negSucc 0) q57 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q337
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q57 q43 _ _ rfl) q336)
                                               have q340 := Oom.fuse_left _ _ _ _ _ _ q297 q57 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q341 := Oom.fuse_cancel _ _ _ _ _ _ q340 q43 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q342 := Oom.fuse_both _ _ _ _ _ _ q341 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q343 := Oom.fuse_cancel _ _ _ _ _ _ q303 q57 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q344 := Oom.fuse_both _ _ _ _ _ _ q343 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q345 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ f.bits))
                                               have q346 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q57 (Oom.dot (Int.negSucc 0) q5 Oom.dotZ))) q345
                                               have q347 := Oom.fuse_pos _ _ _ _ _ _ q344 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q346
                                               have q348 := Oom.fuse_neg _ _ _ _ _ _ q342 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q347
                                               have q349 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q339 q348)
                                               have q350 := Oom.fuse_cancel _ _ _ _ _ _ q303 q43 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q351 := Oom.fuse_both _ _ _ _ _ _ q350 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q352 := Oom.fuse_pos _ _ _ _ _ _ q351 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q349
                                               have q353 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q40) _ (shield_eq 104) (@Eq.refl Bool true)
                                               have q354 := Oom.fuse_right _ _ _ _ _ _ q72 q7 (Int.negSucc 103) (Int.ofNat 1) rfl
                                               have q355 := Oom.fuse_left _ _ _ _ _ _ q354 q74 (Int.negSucc 103) (Int.negSucc 0) rfl
                                               have q356 := Oom.fuse_cancel _ _ _ _ _ _ q355 q42 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q357 := Oom.fuse_both _ _ _ _ _ _ q356 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q360 := fun (q358 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q74 (Oom.dot (Int.negSucc 0) q80 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                 (Oom.eq_bwd _ _ (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q80 q74 _ _ rfl) q358)
                                               have q361 := Oom.fuse_right _ _ _ _ _ _ q4 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q362 := Oom.fuse_left _ _ _ _ _ _ q361 q80 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q363 := Oom.fuse_cancel _ _ _ _ _ _ q362 q74 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q364 := Oom.fuse_both _ _ _ _ _ _ q363 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q365 := Oom.fuse_cancel _ _ _ _ _ _ q16 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q366 := Oom.fuse_cancel _ _ _ _ _ _ q365 q80 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q367 := Oom.fuse_both _ _ _ _ _ _ q366 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q368 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q80 (Oom.dot (Int.negSucc 0) q7 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S)))
                                               have q369 := Oom.fuse_pos _ _ _ _ _ _ q367 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q368
                                               have q370 := Oom.fuse_neg _ _ _ _ _ _ q364 rfl rfl rfl false false q369
                                               have q371 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q360 q370)
                                               have q372 := Oom.fuse_cancel _ _ _ _ _ _ q365 q74 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q373 := Oom.fuse_both _ _ _ _ _ _ q372 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q374 := Oom.fuse_pos _ _ _ _ _ _ q373 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q371
                                               have q375 := Oom.fuse_neg _ _ _ _ _ _ q357 rfl rfl rfl false false q374
                                               have q376 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q42 (Oom.dot (Int.negSucc 103) q74 Oom.dotZ)))) _ q353 q375
                                               have q377 := Oom.fuse_pos _ _ _ _ _ _ q335 rfl rfl rfl true _ q352 (Oom.FM.Forward.toHolds _ _ q376)
                                               have q378 := Oom.fuse_neg _ _ _ _ _ _ q331 rfl rfl rfl false false q377
                                               have q379 := Oom.fuse_right _ _ _ _ _ _ q16 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q380 := Oom.fuse_cancel _ _ _ _ _ _ q379 q43 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q381 := Oom.fuse_both _ _ _ _ _ _ q380 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q382 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q383 := Oom.fuse_pos _ _ _ _ _ _ q382 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q221
                                               have q384 := Oom.fuse_pos _ _ _ _ _ _ q381 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q383 q349
                                               let q385 := Oom.dot (Int.negSucc 103) q7 (Oom.dot (Int.negSucc 0) q5 Oom.dotZ)
                                               let q386 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q41 q385)
                                               have q387 := Oom.FM.Forward.constImp (Oom.Miss false q386) _ q384
                                               have q388 := Oom.fuse_right _ _ _ _ _ _ q16 q7 (Int.negSucc 103) (Int.negSucc 103) rfl
                                               have q389 := Oom.fuse_cancel _ _ _ _ _ _ q388 q42 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q390 := Oom.fuse_both _ _ _ _ _ _ q389 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q391 := Oom.fuse_pos _ _ _ _ _ _ q138 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q134
                                               have q392 := Oom.fuse_pos _ _ _ _ _ _ q99 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q391 q200
                                               have q393 := Oom.fuse_pos _ _ _ _ _ _ q390 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q392 (Oom.FM.Forward.toHolds _ _ q376)
                                               have q394 := Oom.FM.Forward.constImp (Oom.Miss false q386) _ q393
                                               have q395 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q327 q378 q387 q394)
                                               have q396 := Oom.fuse_cancel _ _ _ _ _ _ q304 q41 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q397 := Oom.fuse_both _ _ _ _ _ _ q396 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q398 := Oom.fuse_pos _ _ _ _ _ _ q397 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q395
                                               have q399 := Oom.fuse_left _ _ _ _ _ _ q298 q41 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q400 := Oom.fuse_cancel _ _ _ _ _ _ q399 q24 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q401 := Oom.fuse_both _ _ _ _ _ _ q400 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q402 := Oom.fuse_neg _ _ _ _ _ _ q401 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q398
                                               have q403 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q322 q402)
                                               have q404 := Oom.fuse_cancel _ _ _ _ _ _ q304 q24 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q405 := Oom.fuse_both _ _ _ _ _ _ q404 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q406 := Oom.fuse_pos _ _ _ _ _ _ q405 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q403
                                               let q408 := Oom.L (q2.P ^ shield 1000)
                                               have q410 := fun (q407 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q310 (Oom.dot (Int.negSucc 0) q408 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q408 q310 _ _ rfl) q407)
                                               have q411 := Oom.fuse_right _ _ _ _ _ _ q4 q9 (Int.negSucc 999) (Int.ofNat 1000) rfl
                                               have q412 := Oom.fuse_left _ _ _ _ _ _ q411 q408 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q413 := Oom.fuse_cancel _ _ _ _ _ _ q412 q310 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q414 := Oom.fuse_both _ _ _ _ _ _ q413 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q415 := Oom.fuse_cancel _ _ _ _ _ _ q16 q9 (Int.ofNat 1000) (Int.negSucc 999) rfl
                                               have q416 := Oom.fuse_cancel _ _ _ _ _ _ q415 q408 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q417 := Oom.fuse_both _ _ _ _ _ _ q416 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q418 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q408 (Oom.dot (Int.negSucc 999) q9 Oom.dotZ))) (@Oom.Laws.L_powRow_lo _ _ _ rfl 1000 (@shield_eq _)
                                                 (@Eq.refl Bool true))
                                               have q419 := Oom.fuse_pos _ _ _ _ _ _ q417 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q418
                                               have q420 := Oom.fuse_neg _ _ _ _ _ _ q414 rfl rfl rfl false false q419
                                               have q421 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q410 q420)
                                               have q422 := Oom.fuse_pos _ _ _ _ _ _ q319 rfl rfl rfl true _ q406 q421
                                               have q423 := Oom.fuse_neg _ _ _ _ _ _ q313 rfl rfl rfl false false q422
                                               have q424 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000) (Int.ofNat 10001)
                                               have q425 := Oom.fuse_cancel _ _ _ _ _ _ q424 q9 (Int.negSucc 999) (Int.ofNat 1) rfl
                                               have q426 := Oom.fuse_both _ _ _ _ _ _ q425 Oom.dotU (Int.negSucc 0) (Int.negSucc 9) (Int.negSucc 0) rfl
                                               have q427 := Oom.fuse_pos _ _ _ _ _ _ q426 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q250
                                               have q428 := Oom.fuse_right _ _ _ _ _ _ q16 q9 (Int.negSucc 999) (Int.negSucc 999) rfl
                                               have q429 := Oom.fuse_cancel _ _ _ _ _ _ q428 q310 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q430 := Oom.fuse_both _ _ _ _ _ _ q429 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q431 := Oom.fuse_pos _ _ _ _ _ _ q430 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q427 q421
                                               let q432 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q294 (Oom.dot (Int.negSucc 999) q9 q385))
                                               have q433 := Oom.FM.Forward.constImp (Oom.Miss false q432) _ q431
                                               have q434 := Oom.fuse_right _ _ _ _ _ _ q379 q7 (Int.negSucc 103) (Int.negSucc 103) rfl
                                               have q435 := Oom.fuse_cancel _ _ _ _ _ _ q434 q24 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q436 := Oom.fuse_both _ _ _ _ _ _ q435 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q437 := Oom.fuse_pos _ _ _ _ _ _ q220 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q221
                                               have q438 := Oom.fuse_pos _ _ _ _ _ _ q217 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q437 q134
                                               have q439 := Oom.fuse_pos _ _ _ _ _ _ q213 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q438 q200
                                               have q440 := Oom.fuse_pos _ _ _ _ _ _ q436 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q439 q403
                                               have q441 := Oom.FM.Forward.constImp (Oom.Miss false q432) _ q440
                                               have q442 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q294 (Oom.dot (Int.negSucc 0) q310 (Oom.dot (Int.negSucc 0) q24 Oom.dotZ)))))
                                                 (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q310 Oom.dotZ))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q24 Oom.dotZ))) _
                                                 (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q3)) q423 q433 q441
                                               have q443 := Oom.fuse_pos _ _ _ _ _ _ q307 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q442)
                                               have q444 := Oom.fuse_neg _ _ _ _ _ _ q302 rfl rfl rfl true true q443
                                               have q448 := fun (q1 : Nat.lt q3 (Request.mass (order₁ g f))) => have q296 := (fun (q293 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q13 (Oom.dot
                                                 (Int.negSucc 0) q294 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q294 q13 _ _ rfl) q293) :); have q445 := (Oom.FM.Forward.toHolds _ _
                                                 (Oom.FM.Forward.lift1 _ _ q296 q444) :); have q446 := (Oom.fuse_pos _ _ _ _ _ _ q288 rfl rfl rfl false _ q292 q445 :);
                                                 (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q13 (Oom.dot (Int.ofNat 1) q11 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                    (@mass₁ c g f)) q282 q446 :)
                                               exact Nat.le_of_not_gt q448))
  have s₂ := shrink g f (g.order₂ f (g.color f K)).mass (by (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 := g.toBase
                                                             let q3 := Base.cap q2 * f.w
                                                             have q4 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                             let q5 := Oom.V f.bits
                                                             have q6 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             let q7 := Oom.V c.S
                                                             have q8 := Oom.fuse_right _ _ _ _ _ _ q6 q7 (Int.ofNat 104) (Int.negSucc 103) rfl
                                                             let q9 := Oom.L q2.P
                                                             have q10 := Oom.fuse_right _ _ _ _ _ _ q8 q9 (Int.ofNat 700) (Int.negSucc 699) rfl
                                                             let q11 := Oom.L (f.w * q2.P ^ shield 700)
                                                             have q12 := Oom.fuse_left _ _ _ _ _ _ q10 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             let q13 := Oom.L (Request.mass (order₂ g f (color g f K)))
                                                             have q14 := Oom.fuse_cancel _ _ _ _ _ _ q12 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q16 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                             have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q18 := Oom.fuse_cancel _ _ _ _ _ _ q17 q7 (Int.negSucc 103) (Int.ofNat 104) rfl
                                                             have q19 := Oom.fuse_cancel _ _ _ _ _ _ q18 q9 (Int.negSucc 699) (Int.ofNat 700) rfl
                                                             have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             let q23 := Oom.L (q2.P ^ shield 700)
                                                             let q24 := Oom.L f.w
                                                             have q27 := fun (q22 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q11 (Oom.dot (Int.ofNat 1) q23 (Oom.dot (Int.ofNat 1) q24 Oom.dotZ)))))
                                                               (q25 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q11 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _
                                                               (@Oom.Order.ins _ q11 _ _ _ (@Oom.Order.step _ _ q24 q23 _ _ rfl) rfl) q22) q25
                                                             have q28 := Oom.fuse_left _ _ _ _ _ _ q8 q24 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q29 := Oom.fuse_right _ _ _ _ _ _ q28 q9 (Int.ofNat 700) (Int.negSucc 699) (@Eq.refl ℤ (Int.negSucc 699))
                                                             have q30 := Oom.fuse_left _ _ _ _ _ _ q29 q23 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 q11 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q33 := Oom.fuse_left _ _ _ _ _ _ q16 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q34 := Oom.fuse_left _ _ _ _ _ _ q33 q7 (Int.negSucc 103) (Int.negSucc 103) rfl
                                                             have q35 := Oom.fuse_left _ _ _ _ _ _ q34 q24 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q36 := Oom.fuse_cancel _ _ _ _ _ _ q35 q9 (Int.negSucc 699) (Int.ofNat 700) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q37 := Oom.fuse_cancel _ _ _ _ _ _ q36 q23 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q38 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             let q40 := c.s ^ shield 104
                                                             let q41 := Oom.L (f.d * q40)
                                                             let q42 := Oom.L q40
                                                             let q43 := Oom.L f.d
                                                             let q45 := Oom.dot (Int.negSucc 0) q41 Oom.dotZ
                                                             have q47 := fun (q39 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q41 (Oom.dot (Int.ofNat 1) q42 (Oom.dot (Int.ofNat 1) q43 Oom.dotZ)))))
                                                               (q44 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q45)) => And.left (@Oom.Laws.L_mulRow_up _ q40 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q41 _ _ _
                                                               (@Oom.Order.step _ _ q43 q42 _ _ rfl) rfl) q39) q44
                                                             have q48 := Oom.fuse_left _ _ _ _ _ _ q8 q43 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q49 := Oom.fuse_left _ _ _ _ _ _ q48 q42 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 q41 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q52 := Oom.fuse_cancel _ _ _ _ _ _ q33 q7 (Int.negSucc 103) (Int.ofNat 104) rfl
                                                             have q53 := Oom.fuse_left _ _ _ _ _ _ q52 q43 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q54 := Oom.fuse_cancel _ _ _ _ _ _ q53 q42 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q55 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q56 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Focus.binary c f))
                                                             let q57 := Oom.L (2 ^ f.bits)
                                                             have q58 := Oom.fuse_left _ _ _ _ _ _ q6 q57 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q59 := Oom.fuse_cancel _ _ _ _ _ _ q58 q43 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q61 := Oom.fuse_cancel _ _ _ _ _ _ q17 q57 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q63 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ f.bits))
                                                             have q64 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q57 (Oom.dot (Int.ofNat 1) q5 Oom.dotZ))) q63
                                                             have q65 := Oom.fuse_pos _ _ _ _ _ _ q62 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q64
                                                             have q66 := Oom.fuse_neg _ _ _ _ _ _ q60 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q65
                                                             have q67 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q43 (Oom.dot (Int.ofNat 1) q57 Oom.dotZ)))) _ q56 q66
                                                             have q68 := Oom.fuse_cancel _ _ _ _ _ _ q17 q43 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q69 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q70 := Oom.fuse_pos _ _ _ _ _ _ q69 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q67)
                                                             have q71 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q40) _ (shield_eq 104) (@Eq.refl Bool true)
                                                             have q72 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 104)
                                                             have q73 := Oom.fuse_right _ _ _ _ _ _ q72 q7 (Int.ofNat 104) (Int.negSucc 0) rfl
                                                             let q74 := Oom.L c.s
                                                             have q75 := Oom.fuse_left _ _ _ _ _ _ q73 q74 (Int.ofNat 104) (Int.ofNat 1) rfl
                                                             have q76 := Oom.fuse_cancel _ _ _ _ _ _ q75 q42 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q77 := Oom.fuse_both _ _ _ _ _ _ q76 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q78 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
                                                             have q79 := Oom.fuse_right _ _ _ _ _ _ q4 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             let q80 := Oom.L (2 ^ c.S)
                                                             have q81 := Oom.fuse_left _ _ _ _ _ _ q79 q80 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q84 := Oom.fuse_cancel _ _ _ _ _ _ q16 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 q80 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q87 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q80 (Oom.dot (Int.ofNat 1) q7 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ
                                                               (2 ^ c.S)))
                                                             have q88 := Oom.fuse_pos _ _ _ _ _ _ q86 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q87
                                                             have q89 := Oom.fuse_neg _ _ _ _ _ _ q83 rfl rfl rfl false false q88
                                                             have q90 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q74 (Oom.dot (Int.ofNat 1) q80 Oom.dotZ)))) _ q78 q89
                                                             have q91 := Oom.fuse_cancel _ _ _ _ _ _ q84 q74 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q93 := Oom.fuse_pos _ _ _ _ _ _ q92 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q90)
                                                             have q94 := Oom.fuse_neg _ _ _ _ _ _ q77 rfl rfl rfl false false q93
                                                             have q95 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104) (Int.ofNat 1)
                                                             let q96 := Oom.V c.R0
                                                             have q97 := Oom.fuse_right _ _ _ _ _ _ q95 q96 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
                                                             have q98 := Oom.fuse_cancel _ _ _ _ _ _ q97 q7 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q99 := Oom.fuse_both _ _ _ _ _ _ q98 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             let q101 := Oom.V (shield 1000000000000000000 * c.M)
                                                             have q103 := fun (q100 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q96 (Oom.dot (Int.negSucc 0) q101 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                               (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q101 q96 _ _ rfl) q100)
                                                             have q104 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                             have q105 := Oom.fuse_left _ _ _ _ _ _ q104 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                             have q106 := Oom.fuse_cancel _ _ _ _ _ _ q105 q101 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q107 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                             have q108 := Oom.fuse_both _ _ _ _ _ _ q106 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q107
                                                             have q109 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                             have q113 := fun (q111 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V
                                                               (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q111)
                                                             have q114 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                             have q115 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q114)
                                                             have q116 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q117 := Oom.fuse_both _ _ _ _ _ _ q116 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                             have q118 := Oom.fuse_pos _ _ _ _ _ _ q117 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q115
                                                             have q119 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q120 := Oom.fuse_cancel _ _ _ _ _ _ q119 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q121 := Oom.fuse_both _ _ _ _ _ _ q120 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                                             have q122 := Oom.fuse_neg _ _ _ _ _ _ q121 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q118
                                                             have q123 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q113 q122)
                                                             have q124 := Oom.fuse_pos _ _ _ _ _ _ q110 rfl rfl rfl true _ Oom.miss_zero q123
                                                             have q125 := Oom.fuse_neg _ _ _ _ _ _ q108 rfl rfl rfl false false q124
                                                             have q126 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q101 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                                               (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q125
                                                             have q127 := Oom.fuse_cancel _ _ _ _ _ _ q16 q101 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q128 := Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                             have q129 := Oom.fuse_pos _ _ _ _ _ _ q128 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q126)
                                                             have q130 := Oom.fuse_left _ _ _ _ _ _ q4 q101 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q131 := Oom.fuse_cancel _ _ _ _ _ _ q130 q96 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q132 := Oom.fuse_both _ _ _ _ _ _ q131 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q107
                                                             have q133 := Oom.fuse_neg _ _ _ _ _ _ q132 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q129
                                                             have q134 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q103 q133)
                                                             have q135 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                             have q136 := Oom.fuse_cancel _ _ _ _ _ _ q135 q96 (Int.negSucc 103999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q137 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             have q138 := Oom.fuse_both _ _ _ _ _ _ q136 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q137
                                                             have q139 := Oom.fuse_pos _ _ _ _ _ _ q138 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q134
                                                             let q141 := Oom.V (shield 1000000000000000000 * c.dS)
                                                             have q143 := fun (q140 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 (Oom.dot (Int.negSucc 0) q141 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
                                                               (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q141 q7 _ _ rfl) q140)
                                                             have q144 := Oom.fuse_right _ _ _ _ _ _ q4 q96 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                                             have q145 := Oom.fuse_left _ _ _ _ _ _ q144 q141 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q146 := Oom.fuse_cancel _ _ _ _ _ _ q145 q7 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q147 := Oom.fuse_both _ _ _ _ _ _ q146 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q148 := Oom.fuse_right _ _ _ _ _ _ q104 q96 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                             have q149 := Oom.fuse_left _ _ _ _ _ _ q148 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                                             have q150 := Oom.fuse_cancel _ _ _ _ _ _ q149 q141 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q151 := Oom.fuse_both _ _ _ _ _ _ q150 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             let q153 := Oom.V (shield 1000000000000000000 * c.R)
                                                             have q155 := fun (q152 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q153 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                               (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q153 _ _ _ rfl) q152)
                                                             have q156 := Oom.fuse_right _ _ _ _ _ _ q4 q96 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                             have q157 := Oom.fuse_left _ _ _ _ _ _ q156 q153 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q158 := Oom.fuse_cancel _ _ _ _ _ _ q157 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q160 := Oom.fuse_right _ _ _ _ _ _ q104 q96 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                             have q161 := Oom.fuse_left _ _ _ _ _ _ q160 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                             have q162 := Oom.fuse_cancel _ _ _ _ _ _ q161 q153 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q163 := Oom.fuse_both _ _ _ _ _ _ q162 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             let q165 := Oom.V (shield 1000000000000000000 * c.R0)
                                                             have q167 := fun (q164 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q165 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                               (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q165 _ _ _ rfl) q164)
                                                             have q168 := Oom.fuse_right _ _ _ _ _ _ q4 q96 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                             have q169 := Oom.fuse_left _ _ _ _ _ _ q168 q165 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q170 := Oom.fuse_cancel _ _ _ _ _ _ q169 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q171 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q172 := Oom.fuse_cancel _ _ _ _ _ _ q16 q96 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                             have q173 := Oom.fuse_cancel _ _ _ _ _ _ q172 q165 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q174 := Oom.fuse_both _ _ _ _ _ _ q173 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q175 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q165 (Oom.dot (Int.negSucc 999999999999999999) q96 Oom.dotZ)))
                                                               (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                             have q176 := Oom.fuse_pos _ _ _ _ _ _ q174 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q175
                                                             have q177 := Oom.fuse_neg _ _ _ _ _ _ q171 rfl rfl rfl false false q176
                                                             have q178 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q167 q177)
                                                             have q179 := Oom.fuse_cancel _ _ _ _ _ _ q172 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q180 := Oom.fuse_both _ _ _ _ _ _ q179 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q181 := Oom.fuse_pos _ _ _ _ _ _ q180 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q178
                                                             have q182 := Oom.fuse_neg _ _ _ _ _ _ q163 rfl rfl rfl false false q181
                                                             have q183 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q153 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                                               (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q182
                                                             have q184 := Oom.fuse_cancel _ _ _ _ _ _ q16 q96 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                             have q185 := Oom.fuse_cancel _ _ _ _ _ _ q184 q153 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q186 := Oom.fuse_both _ _ _ _ _ _ q185 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q187 := Oom.fuse_pos _ _ _ _ _ _ q186 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q183)
                                                             have q188 := Oom.fuse_neg _ _ _ _ _ _ q159 rfl rfl rfl false false q187
                                                             have q189 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q155 q188)
                                                             have q190 := Oom.fuse_cancel _ _ _ _ _ _ q184 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q191 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q192 := Oom.fuse_pos _ _ _ _ _ _ q191 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q189
                                                             have q193 := Oom.fuse_neg _ _ _ _ _ _ q151 rfl rfl rfl false false q192
                                                             have q194 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q141 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                                               (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q193
                                                             have q195 := Oom.fuse_cancel _ _ _ _ _ _ q16 q96 (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                               (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                                             have q196 := Oom.fuse_cancel _ _ _ _ _ _ q195 q141 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q197 := Oom.fuse_both _ _ _ _ _ _ q196 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q198 := Oom.fuse_pos _ _ _ _ _ _ q197 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q194)
                                                             have q199 := Oom.fuse_neg _ _ _ _ _ _ q147 rfl rfl rfl false false q198
                                                             have q200 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q143 q199)
                                                             have q201 := Oom.fuse_pos _ _ _ _ _ _ q99 rfl rfl rfl true _ q139 q200
                                                             have q202 := Oom.fuse_right _ _ _ _ _ _ q4 q7 (Int.ofNat 104) (Int.negSucc 103) rfl
                                                             have q203 := Oom.fuse_cancel _ _ _ _ _ _ q202 q42 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q204 := Oom.fuse_both _ _ _ _ _ _ q203 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q205 := Oom.fuse_neg _ _ _ _ _ _ q204 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q201
                                                             let q206 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q42 Oom.dotZ)
                                                             have q207 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q42 (Oom.dot (Int.ofNat 104) q74 Oom.dotZ))))
                                                               (Oom.Miss false q206) _ q71 q94 q205
                                                             have q208 := Oom.fuse_pos _ _ _ _ _ _ q55 rfl rfl rfl true _ q70 (Oom.FM.Forward.toHolds _ _ q207)
                                                             have q209 := Oom.fuse_neg _ _ _ _ _ _ q51 rfl rfl rfl false false q208
                                                             have q210 := Oom.fuse_left _ _ _ _ _ _ q95 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q211 := Oom.fuse_right _ _ _ _ _ _ q210 q96 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
                                                             have q212 := Oom.fuse_cancel _ _ _ _ _ _ q211 q7 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q213 := Oom.fuse_both _ _ _ _ _ _ q212 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q214 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                             have q215 := Oom.fuse_left _ _ _ _ _ _ q214 q5 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q216 := Oom.fuse_cancel _ _ _ _ _ _ q215 q96 (Int.negSucc 103999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q217 := Oom.fuse_both _ _ _ _ _ _ q216 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999)
                                                               (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q137
                                                             have q218 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                             have q219 := Oom.fuse_cancel _ _ _ _ _ _ q218 q5 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q220 := Oom.fuse_both _ _ _ _ _ _ q219 Oom.dotU (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 0)
                                                               (Int.negSucc 0) q137
                                                             have q221 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor f.bits)
                                                             have q222 := Oom.fuse_pos _ _ _ _ _ _ q220 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q221
                                                             have q223 := Oom.fuse_pos _ _ _ _ _ _ q217 rfl rfl rfl true _ q222 q134
                                                             have q224 := Oom.fuse_pos _ _ _ _ _ _ q213 rfl rfl rfl true _ q223 q200
                                                             have q225 := Oom.fuse_cancel _ _ _ _ _ _ q8 q41 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q226 := Oom.fuse_both _ _ _ _ _ _ q225 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q227 := Oom.fuse_neg _ _ _ _ _ _ q226 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q224
                                                             have q228 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q47 q209 q227)
                                                             have q229 := Oom.fuse_cancel _ _ _ _ _ _ q18 q41 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q230 := Oom.fuse_both _ _ _ _ _ _ q229 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q231 := Oom.fuse_pos _ _ _ _ _ _ q230 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q228
                                                             have q232 := Oom.fuse_left _ _ _ _ _ _ q8 q41 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q233 := Oom.fuse_cancel _ _ _ _ _ _ q232 q24 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q234 := Oom.fuse_both _ _ _ _ _ _ q233 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q235 := Oom.fuse_neg _ _ _ _ _ _ q234 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q231
                                                             have q236 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q24 (Oom.dot (Int.ofNat 1) q41 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                               (@Oom.eq_le _ _ (@Focus.w_eq c f))) q235
                                                             have q237 := Oom.fuse_cancel _ _ _ _ _ _ q18 q24 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q238 := Oom.fuse_both _ _ _ _ _ _ q237 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q239 := Oom.fuse_pos _ _ _ _ _ _ q238 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q236)
                                                             have q242 := fun (q240 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q9 (Oom.dot (Int.negSucc 0) (Oom.L 1024) Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                               (@Base.P_min c.k c.M q2) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q9 _ _ rfl) q240)
                                                             have q243 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L 1024) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q244 := Oom.fuse_cancel _ _ _ _ _ _ q243 q9 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q245 := Oom.fuse_both _ _ _ _ _ _ q244 Oom.dotU (Int.ofNat 0) (Int.negSucc 9) (Int.ofNat 10) rfl
                                                             have q246 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L 1024) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q247 := Oom.fuse_both _ _ _ _ _ _ q246 Oom.dotU (Int.ofNat 10) (Int.negSucc 9) (Int.ofNat 0) rfl
                                                             have q248 := Oom.fuse_pos _ _ _ _ _ _ q247 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1024 rfl 10 (@Eq.refl Bool true)))
                                                             have q249 := Oom.fuse_neg _ _ _ _ _ _ q245 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q248
                                                             have q250 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q242 q249)
                                                             have q251 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 700) (Int.ofNat 7001)
                                                             have q252 := Oom.fuse_cancel _ _ _ _ _ _ q251 q9 (Int.negSucc 699) (Int.ofNat 1) rfl
                                                             have q253 := Oom.fuse_both _ _ _ _ _ _ q252 Oom.dotU (Int.negSucc 0) (Int.negSucc 9) (Int.negSucc 0) rfl
                                                             have q254 := Oom.fuse_pos _ _ _ _ _ _ q253 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q250
                                                             have q255 := Oom.fuse_right _ _ _ _ _ _ q4 q9 (Int.ofNat 700) (Int.negSucc 699) rfl
                                                             have q256 := Oom.fuse_cancel _ _ _ _ _ _ q255 q23 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q257 := Oom.fuse_both _ _ _ _ _ _ q256 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q258 := Oom.fuse_neg _ _ _ _ _ _ q257 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q254
                                                             have q259 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q23 (Oom.dot (Int.ofNat 700) q9 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                               (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q23 Oom.dotZ))) _ (@Oom.Laws.L_powRow_up _ _ _ rfl 700 (@shield_eq _) (@Eq.refl Bool true)) (@Oom.FM.Forward.trivialImp _) q258
                                                             have q260 := Oom.fuse_pos _ _ _ _ _ _ q38 rfl rfl rfl true _ q239 (Oom.FM.Forward.toHolds _ _ q259)
                                                             have q261 := Oom.fuse_neg _ _ _ _ _ _ q32 rfl rfl rfl false false q260
                                                             have q262 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 700) (Int.ofNat 1)
                                                             have q263 := Oom.fuse_left _ _ _ _ _ _ q262 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q264 := Oom.fuse_left _ _ _ _ _ _ q263 q7 (Int.negSucc 103) (Int.negSucc 103) rfl
                                                             have q265 := Oom.fuse_cancel _ _ _ _ _ _ q264 q9 (Int.negSucc 699) (Int.ofNat 1) rfl
                                                             have q266 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.negSucc 0) (Int.negSucc 9) (Int.negSucc 7000) rfl
                                                             have q267 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000007001)
                                                             have q268 := Oom.fuse_cancel _ _ _ _ _ _ q267 q5 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q269 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000007000)
                                                             have q270 := Oom.fuse_both _ _ _ _ _ _ q268 Oom.dotU (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000007000) (Int.ofNat 0)
                                                               (Int.negSucc 0) q269
                                                             have q271 := Oom.fuse_pos _ _ _ _ _ _ q270 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q221
                                                             have q272 := Oom.fuse_both _ _ _ _ _ _ q216 Oom.dotU (Int.negSucc 7000) (Int.negSucc 999999999999999999999999999999999999)
                                                               (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000007000) rfl
                                                             have q273 := Oom.fuse_pos _ _ _ _ _ _ q272 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q271 q134
                                                             have q274 := Oom.fuse_both _ _ _ _ _ _ q212 Oom.dotU (Int.negSucc 7000) (Int.ofNat 0) (Int.negSucc 7000) rfl
                                                             have q275 := Oom.fuse_pos _ _ _ _ _ _ q274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q273 q200
                                                             have q276 := Oom.fuse_pos _ _ _ _ _ _ q266 rfl rfl rfl true _ q275 q250
                                                             have q277 := Oom.fuse_cancel _ _ _ _ _ _ q10 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q278 := Oom.fuse_both _ _ _ _ _ _ q277 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q279 := Oom.fuse_neg _ _ _ _ _ _ q278 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q276
                                                             have q280 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q27 q261 q279)
                                                             have q281 := Oom.fuse_pos _ _ _ _ _ _ q21 rfl rfl rfl true _ Oom.miss_zero q280
                                                             have q282 := Oom.fuse_neg _ _ _ _ _ _ q15 rfl rfl rfl false false q281
                                                             have q283 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 300)
                                                             have q284 := Oom.fuse_cancel _ _ _ _ _ _ q283 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q285 := Oom.fuse_cancel _ _ _ _ _ _ q284 q7 (Int.ofNat 104) (Int.negSucc 103) rfl
                                                             have q286 := Oom.fuse_both _ _ _ _ _ _ q285 q9 (Int.ofNat 700) (Int.negSucc 999) (Int.negSucc 0) rfl
                                                             have q287 := Oom.fuse_cancel _ _ _ _ _ _ q286 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q288 := Oom.fuse_both _ _ _ _ _ _ q287 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q289 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 10)
                                                             have q290 := Oom.fuse_cancel _ _ _ _ _ _ q289 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q291 := Oom.fuse_both _ _ _ _ _ _ q290 Oom.dotU (Int.ofNat 0) (Int.negSucc 9) (Int.negSucc 0) rfl
                                                             have q292 := Oom.fuse_pos _ _ _ _ _ _ q291 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q250
                                                             let q294 := Oom.L q3
                                                             have q297 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q298 := Oom.fuse_right _ _ _ _ _ _ q297 q7 (Int.negSucc 103) (Int.ofNat 104) rfl
                                                             have q299 := Oom.fuse_right _ _ _ _ _ _ q298 q9 (Int.negSucc 999) (Int.ofNat 1000) rfl
                                                             have q300 := Oom.fuse_left _ _ _ _ _ _ q299 q294 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q301 := Oom.fuse_cancel _ _ _ _ _ _ q300 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q302 := Oom.fuse_both _ _ _ _ _ _ q301 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q303 := Oom.fuse_cancel _ _ _ _ _ _ q16 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q304 := Oom.fuse_cancel _ _ _ _ _ _ q303 q7 (Int.ofNat 104) (Int.negSucc 103) rfl
                                                             have q305 := Oom.fuse_cancel _ _ _ _ _ _ q304 q9 (Int.ofNat 1000) (Int.negSucc 999) rfl
                                                             have q306 := Oom.fuse_cancel _ _ _ _ _ _ q305 q294 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q307 := Oom.fuse_both _ _ _ _ _ _ q306 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q308 := Oom.fuse_left _ _ _ _ _ _ q298 q24 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q309 := Oom.fuse_right _ _ _ _ _ _ q308 q9 (Int.negSucc 999) (Int.ofNat 1000) (@Eq.refl ℤ (Int.ofNat 1000))
                                                             let q310 := Oom.L (Base.cap q2)
                                                             have q311 := Oom.fuse_left _ _ _ _ _ _ q309 q310 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q312 := Oom.fuse_cancel _ _ _ _ _ _ q311 q294 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q313 := Oom.fuse_both _ _ _ _ _ _ q312 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q314 := Oom.fuse_left _ _ _ _ _ _ q16 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q315 := Oom.fuse_left _ _ _ _ _ _ q314 q7 (Int.ofNat 104) (Int.ofNat 104) rfl
                                                             have q316 := Oom.fuse_left _ _ _ _ _ _ q315 q24 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q317 := Oom.fuse_cancel _ _ _ _ _ _ q316 q9 (Int.ofNat 1000) (Int.negSucc 999) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q318 := Oom.fuse_cancel _ _ _ _ _ _ q317 q310 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q319 := Oom.fuse_both _ _ _ _ _ _ q318 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q322 := fun (q320 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q24 q45))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _
                                                               (@Focus.w_eq c f))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q41 q24 _ q45 rfl) q320)
                                                             have q327 := fun (q323 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q41 (Oom.dot (Int.negSucc 0) q42 (Oom.dot (Int.negSucc 0) q43 Oom.dotZ)))))
                                                               (q324 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q43 Oom.dotZ))) (q325 : Oom.Miss false q206) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                                                               (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q41 _ _ _ (@Oom.Order.step _ _ q43 q42 _ _ rfl) rfl) q323) q324 q325
                                                             have q328 := Oom.fuse_left _ _ _ _ _ _ q298 q43 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q329 := Oom.fuse_left _ _ _ _ _ _ q328 q42 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q330 := Oom.fuse_cancel _ _ _ _ _ _ q329 q41 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q331 := Oom.fuse_both _ _ _ _ _ _ q330 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q332 := Oom.fuse_cancel _ _ _ _ _ _ q314 q7 (Int.ofNat 104) (Int.negSucc 103) rfl
                                                             have q333 := Oom.fuse_left _ _ _ _ _ _ q332 q43 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q334 := Oom.fuse_cancel _ _ _ _ _ _ q333 q42 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q335 := Oom.fuse_both _ _ _ _ _ _ q334 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q337 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.binary c f))
                                                             have q339 := fun (q336 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q43 (Oom.dot (Int.negSucc 0) q57 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q337
                                                               (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q57 q43 _ _ rfl) q336)
                                                             have q340 := Oom.fuse_left _ _ _ _ _ _ q297 q57 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q341 := Oom.fuse_cancel _ _ _ _ _ _ q340 q43 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q342 := Oom.fuse_both _ _ _ _ _ _ q341 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q343 := Oom.fuse_cancel _ _ _ _ _ _ q303 q57 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q344 := Oom.fuse_both _ _ _ _ _ _ q343 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q345 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ f.bits))
                                                             have q346 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q57 (Oom.dot (Int.negSucc 0) q5 Oom.dotZ))) q345
                                                             have q347 := Oom.fuse_pos _ _ _ _ _ _ q344 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q346
                                                             have q348 := Oom.fuse_neg _ _ _ _ _ _ q342 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q347
                                                             have q349 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q339 q348)
                                                             have q350 := Oom.fuse_cancel _ _ _ _ _ _ q303 q43 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q351 := Oom.fuse_both _ _ _ _ _ _ q350 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q352 := Oom.fuse_pos _ _ _ _ _ _ q351 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q349
                                                             have q353 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q40) _ (shield_eq 104) (@Eq.refl Bool true)
                                                             have q354 := Oom.fuse_right _ _ _ _ _ _ q72 q7 (Int.negSucc 103) (Int.ofNat 1) rfl
                                                             have q355 := Oom.fuse_left _ _ _ _ _ _ q354 q74 (Int.negSucc 103) (Int.negSucc 0) rfl
                                                             have q356 := Oom.fuse_cancel _ _ _ _ _ _ q355 q42 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q357 := Oom.fuse_both _ _ _ _ _ _ q356 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q360 := fun (q358 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q74 (Oom.dot (Int.negSucc 0) q80 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                               (Oom.eq_bwd _ _ (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q80 q74 _ _ rfl) q358)
                                                             have q361 := Oom.fuse_right _ _ _ _ _ _ q4 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q362 := Oom.fuse_left _ _ _ _ _ _ q361 q80 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q363 := Oom.fuse_cancel _ _ _ _ _ _ q362 q74 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q364 := Oom.fuse_both _ _ _ _ _ _ q363 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q365 := Oom.fuse_cancel _ _ _ _ _ _ q16 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q366 := Oom.fuse_cancel _ _ _ _ _ _ q365 q80 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q367 := Oom.fuse_both _ _ _ _ _ _ q366 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q368 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q80 (Oom.dot (Int.negSucc 0) q7 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                                                               (2 ^ c.S)))
                                                             have q369 := Oom.fuse_pos _ _ _ _ _ _ q367 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q368
                                                             have q370 := Oom.fuse_neg _ _ _ _ _ _ q364 rfl rfl rfl false false q369
                                                             have q371 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q360 q370)
                                                             have q372 := Oom.fuse_cancel _ _ _ _ _ _ q365 q74 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q373 := Oom.fuse_both _ _ _ _ _ _ q372 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q374 := Oom.fuse_pos _ _ _ _ _ _ q373 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q371
                                                             have q375 := Oom.fuse_neg _ _ _ _ _ _ q357 rfl rfl rfl false false q374
                                                             have q376 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q42 (Oom.dot (Int.negSucc 103) q74 Oom.dotZ)))) _ q353 q375
                                                             have q377 := Oom.fuse_pos _ _ _ _ _ _ q335 rfl rfl rfl true _ q352 (Oom.FM.Forward.toHolds _ _ q376)
                                                             have q378 := Oom.fuse_neg _ _ _ _ _ _ q331 rfl rfl rfl false false q377
                                                             have q379 := Oom.fuse_right _ _ _ _ _ _ q16 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q380 := Oom.fuse_cancel _ _ _ _ _ _ q379 q43 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q381 := Oom.fuse_both _ _ _ _ _ _ q380 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q382 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q383 := Oom.fuse_pos _ _ _ _ _ _ q382 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q221
                                                             have q384 := Oom.fuse_pos _ _ _ _ _ _ q381 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q383 q349
                                                             let q385 := Oom.dot (Int.negSucc 103) q7 (Oom.dot (Int.negSucc 0) q5 Oom.dotZ)
                                                             let q386 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q41 q385)
                                                             have q387 := Oom.FM.Forward.constImp (Oom.Miss false q386) _ q384
                                                             have q388 := Oom.fuse_right _ _ _ _ _ _ q16 q7 (Int.negSucc 103) (Int.negSucc 103) rfl
                                                             have q389 := Oom.fuse_cancel _ _ _ _ _ _ q388 q42 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q390 := Oom.fuse_both _ _ _ _ _ _ q389 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q391 := Oom.fuse_pos _ _ _ _ _ _ q138 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q134
                                                             have q392 := Oom.fuse_pos _ _ _ _ _ _ q99 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q391 q200
                                                             have q393 := Oom.fuse_pos _ _ _ _ _ _ q390 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q392 (Oom.FM.Forward.toHolds _ _ q376)
                                                             have q394 := Oom.FM.Forward.constImp (Oom.Miss false q386) _ q393
                                                             have q395 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q327 q378 q387 q394)
                                                             have q396 := Oom.fuse_cancel _ _ _ _ _ _ q304 q41 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q397 := Oom.fuse_both _ _ _ _ _ _ q396 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q398 := Oom.fuse_pos _ _ _ _ _ _ q397 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q395
                                                             have q399 := Oom.fuse_left _ _ _ _ _ _ q298 q41 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q400 := Oom.fuse_cancel _ _ _ _ _ _ q399 q24 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q401 := Oom.fuse_both _ _ _ _ _ _ q400 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q402 := Oom.fuse_neg _ _ _ _ _ _ q401 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q398
                                                             have q403 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q322 q402)
                                                             have q404 := Oom.fuse_cancel _ _ _ _ _ _ q304 q24 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q405 := Oom.fuse_both _ _ _ _ _ _ q404 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q406 := Oom.fuse_pos _ _ _ _ _ _ q405 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q403
                                                             let q408 := Oom.L (q2.P ^ shield 1000)
                                                             have q410 := fun (q407 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q310 (Oom.dot (Int.negSucc 0) q408 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                               (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q408 q310 _ _ rfl) q407)
                                                             have q411 := Oom.fuse_right _ _ _ _ _ _ q4 q9 (Int.negSucc 999) (Int.ofNat 1000) rfl
                                                             have q412 := Oom.fuse_left _ _ _ _ _ _ q411 q408 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q413 := Oom.fuse_cancel _ _ _ _ _ _ q412 q310 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q414 := Oom.fuse_both _ _ _ _ _ _ q413 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q415 := Oom.fuse_cancel _ _ _ _ _ _ q16 q9 (Int.ofNat 1000) (Int.negSucc 999) rfl
                                                             have q416 := Oom.fuse_cancel _ _ _ _ _ _ q415 q408 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q417 := Oom.fuse_both _ _ _ _ _ _ q416 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q418 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q408 (Oom.dot (Int.negSucc 999) q9 Oom.dotZ))) (@Oom.Laws.L_powRow_lo _ _ _ rfl 1000
                                                               (@shield_eq _) (@Eq.refl Bool true))
                                                             have q419 := Oom.fuse_pos _ _ _ _ _ _ q417 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q418
                                                             have q420 := Oom.fuse_neg _ _ _ _ _ _ q414 rfl rfl rfl false false q419
                                                             have q421 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q410 q420)
                                                             have q422 := Oom.fuse_pos _ _ _ _ _ _ q319 rfl rfl rfl true _ q406 q421
                                                             have q423 := Oom.fuse_neg _ _ _ _ _ _ q313 rfl rfl rfl false false q422
                                                             have q424 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000) (Int.ofNat 10001)
                                                             have q425 := Oom.fuse_cancel _ _ _ _ _ _ q424 q9 (Int.negSucc 999) (Int.ofNat 1) rfl
                                                             have q426 := Oom.fuse_both _ _ _ _ _ _ q425 Oom.dotU (Int.negSucc 0) (Int.negSucc 9) (Int.negSucc 0) rfl
                                                             have q427 := Oom.fuse_pos _ _ _ _ _ _ q426 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q250
                                                             have q428 := Oom.fuse_right _ _ _ _ _ _ q16 q9 (Int.negSucc 999) (Int.negSucc 999) rfl
                                                             have q429 := Oom.fuse_cancel _ _ _ _ _ _ q428 q310 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q430 := Oom.fuse_both _ _ _ _ _ _ q429 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q431 := Oom.fuse_pos _ _ _ _ _ _ q430 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q427 q421
                                                             let q432 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q294 (Oom.dot (Int.negSucc 999) q9 q385))
                                                             have q433 := Oom.FM.Forward.constImp (Oom.Miss false q432) _ q431
                                                             have q434 := Oom.fuse_right _ _ _ _ _ _ q379 q7 (Int.negSucc 103) (Int.negSucc 103) rfl
                                                             have q435 := Oom.fuse_cancel _ _ _ _ _ _ q434 q24 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q436 := Oom.fuse_both _ _ _ _ _ _ q435 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q437 := Oom.fuse_pos _ _ _ _ _ _ q220 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q221
                                                             have q438 := Oom.fuse_pos _ _ _ _ _ _ q217 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q437 q134
                                                             have q439 := Oom.fuse_pos _ _ _ _ _ _ q213 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q438 q200
                                                             have q440 := Oom.fuse_pos _ _ _ _ _ _ q436 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q439 q403
                                                             have q441 := Oom.FM.Forward.constImp (Oom.Miss false q432) _ q440
                                                             have q442 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q294 (Oom.dot (Int.negSucc 0) q310 (Oom.dot
                                                               (Int.negSucc 0) q24 Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q310 Oom.dotZ))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                                                               (Oom.dot (Int.negSucc 0) q24 Oom.dotZ))) _ (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q3)) q423 q433 q441
                                                             have q443 := Oom.fuse_pos _ _ _ _ _ _ q307 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q442)
                                                             have q444 := Oom.fuse_neg _ _ _ _ _ _ q302 rfl rfl rfl true true q443
                                                             have q448 := fun (q1 : Nat.lt q3 (Request.mass (order₂ g f (color g f K)))) => have q296 := (fun (q293 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q13
                                                               (Oom.dot (Int.negSucc 0) q294 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q294 q13 _ _ rfl) q293) :);
                                                               have q445 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q296 q444) :); have q446 := (Oom.fuse_pos _ _ _ _ _ _ q288 rfl rfl rfl false _ q292 q445 :);
                                                               (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q13 (Oom.dot (Int.ofNat 1) q11 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                                  (@mass₂ c g f _)) q282 q446 :)
                                                             exact Nat.le_of_not_gt q448))
  simp [ticks, meter]
  linear_combination cancel g f + s₁ + s₂ + b₁ + b₂

variable {w b : ℕ}

def traffic (K : Key g.Edge w b) (t : Bool) :=
  ∑ a : g.Track, (K.width (g.link t a)).val

def movement (K : Key g.Edge w b) : ℝ :=
  ∑ a : g.Move, (K.width (g.move a)).val * (g.fare a.2.1 a.2.2 : ℝ)

/-- Within-row cost plus link traffic (link unit cost 1);
bridges free as far as ordinary cost is concerned. -/
lemma split_charge (K : Key g.Edge w b) :
    charges g.market K = g.movement K + ↑(∑ t, g.traffic K t) := by
  change (∑ a, (K.width a).val * (g.cost a : ℝ)) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type (α₁ := Bool)]
  simp [Base.cost, traffic]
  rfl

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Data
