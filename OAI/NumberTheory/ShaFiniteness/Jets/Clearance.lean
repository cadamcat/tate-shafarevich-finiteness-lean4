-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Jets.Arena
public import OAI.NumberTheory.RankCircuits.EC.Parameter
public import OAI.NumberTheory.RankCircuits.EC.Metric
public import OAI.NumberTheory.RankCircuits.EC.Extend

/-! ## Pole clearance at the distinguished primes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace Jets

/-- Powers of two. -/
def Dyad (d : ℕ) : Prop := ∃ n : ℕ, d = 2 ^ n

namespace Dyad

variable {d j : ℕ}

lemma two (k : ℕ) : Dyad (2^k) := ⟨k,rfl⟩

lemma pos (h : Dyad d) : 0 < d := by obtain ⟨_,rfl⟩ := h; positivity

lemma D (u : Param) : Dyad u.D := ⟨_,u.D_dyadic⟩

lemma mul (h : Dyad d) (k : Dyad j) : Dyad (d*j) := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨_,rfl⟩ := k
  exact ⟨_,(pow_add ..).symm⟩

lemma of_dvd (h : Dyad d) (hd : j ∣ d) : Dyad j := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨_,_,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨_,he⟩

lemma fifteen (h : Dyad d) {P : Pt} (hp : addOrderOf P = 15) :
    addOrderOf (d • P) = 15 := by
  have hc : Nat.Coprime (addOrderOf P) d := by
    obtain ⟨_,rfl⟩ := h
    rw [hp]; exact Nat.Coprime.pow_right _ (by decide)
  rw [addOrderOf_nsmul' _ h.pos.ne', hc.gcd_eq_one, Nat.div_one, hp]

lemma unit (h : Dyad d) {E : Geo} {p : Nat.Primes} (hp : E.Good p)
    (e : ℂ ≃+* Cp p) : (World.fin e).v d = 1 := by
  obtain ⟨_,rfl⟩ := h
  rw [World.v_nat_unit]
  intro hd
  have := Nat.le_of_dvd (by decide) (p.prop.dvd_of_dvd_pow hd)
  have := hp.1
  omega

end Dyad

lemma rho_fifteen (E : Geo) {p : Nat.Primes} (e : ℂ ≃+* Cp p)
    {P : Pt} (hp : addOrderOf P = 15) : E.rho (.fin e) P = 1 := by
  have he : ¬ p.val ∣ 3 ∨ ¬ p.val ∣ 5 := by
    by_cases h : p.val ∣ 3
    · right
      intro h'
      exact p.prop.not_dvd_one (Nat.dvd_gcd h h')
    exact .inl h
  obtain ⟨i,j,hv,hij,hj⟩ : ∃ i j : ℕ, ¬ p.val ∣ i ∧ i*j=15 ∧ ¬ 15 ∣ j :=
    he.elim (fun h => ⟨3,5,h,rfl,by decide⟩) (fun h => ⟨5,3,h,rfl,by decide⟩)
  have hg : j • P ∈ grid i := by
    rw [mem_grid, ← mul_smul, hij, ← hp, addOrderOf_nsmul_eq_zero]
  have hn : j • P ≠ 0 := by rwa [Ne, ← addOrderOf_dvd_iff_nsmul_eq_zero, hp]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Model.rho E.toModel (World.fin e) P
   have q3 := @Model.rho_grid_unit E.toModel _ (@World.instUltraComplexVFin p e) _ _ (@Iff.mpr _ _ (@World.v_nat_unit p e i) hv) hg hn
   let q4 : ℝ := Tropic.Step.one Mist.kit
   let q5 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q4)
   let q6 := Model.rho E.toModel (World.fin e) (j • P)
   let q7 := World.loss (World.fin e) (Nat.cast j)
   let q8 : ℝ := Tropic.Op.mul Mist.kit q7 q2
   have q9 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h => Real.log q2) fun h => Real.log q6))
                                              (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q7) fun h => Tropic.Op.add Mist.kit (Real.log q7) (Real.log q2)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q7) (Real.log q2)) (Real.log q8)) (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q8)))) }) 3 (Real.log q6) 21 rfl rfl
   have q10 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h => Real.log q2) fun h => Real.log q6))
                                               (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q7) fun h => Tropic.Op.add Mist.kit (Real.log q7) (Real.log q2)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q7) (Real.log q2)) (Real.log q8)) (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q8)))) }) 1 (Real.log q4) 21 rfl rfl
   have q11 := Tropic.Lin.req _ _ _ _ q9 _ _ q10 (Mist.Rule.eq_log _ q4 q3)
   have q12 := Tropic.Lin.rzPlus _ _ _ q11 _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 4 _ 21 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 21 rfl rfl) _ _ (@Tropic.spot_intro _ _ 5 _ 21 rfl rfl) rfl)
   have q13 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q4)
   have q14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 q5 21 rfl rfl) _ _ q10 _ _ (@Tropic.spot_intro _ _ 2 _ 21 rfl rfl) q13
   have q15 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ _ 4 _ 21 rfl rfl) _ _ q10 (@Mist.Rule.eq_log q7 q4 (@World.loss_ultra _ (@World.instUltraComplexVFin p e) _)))
   have q16 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h => Real.log q2) fun h => Real.log q6))
                                               (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q7) fun h => Tropic.Op.add Mist.kit (Real.log q7) (Real.log q2)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q7) (Real.log q2)) (Real.log q8)) (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q8)))) }) 8 (Tropic.Op.sub Mist.kit (Real.log q6)
     (Real.log q8)) 21 rfl rfl
   have q17 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h => Real.log q2) fun h => Real.log q6))
                                               (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q7) fun h => Tropic.Op.add Mist.kit (Real.log q7) (Real.log q2)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q7) (Real.log q2)) (Real.log q8)) (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q8)))) }) 7 (Real.log q8) 21 rfl rfl
   have q18 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q8)
   have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q9 q18) _ q15
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 6 _ 21 rfl rfl) _ _ (@Tropic.spot_intro _ _ 7 _ 21 rfl rfl) _ _ (@Tropic.spot_intro _ _ 5 _ 21 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ q19
   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q14 _ q12) _ q20
   have q22 := Tropic.Step.of_zero Mist.kit (Real.log q4) true Real.log_one
   have q23 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q10 q22)
   let q26 : ℝ := Tropic.Op.sub Mist.kit q2 q4
   have q27 := @Iff.mp (q2 ≤ 1) (Tropic.Good Mist.kit true true q26) (Tropic.Op.leSub Mist.kit q2 q4) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ _ P)))
   have q30 := And.left (Model.rho_basic E.toModel (World.fin e) P)
   have q32 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q8)) (Tropic.Op.leSub Mist.kit q6 q8) (Model.rho_nsmul E.toModel (World.fin e) j P)
   have q36 := @World.loss_ultra _ (@World.instUltraComplexVFin p e) (Nat.cast j)
   have q37 := @Iff.mp (Tropic.Good Mist.kit true false q6) (Tropic.Good Mist.kit true false q4) (Mist.Rule.eq_sign _ q4 false q3) (@And.left _ _ (@Model.rho_basic _ _ _))
   have q38 := @Iff.mpr (Tropic.Good Mist.kit true false q7) (Tropic.Good Mist.kit true false q4) (Mist.Rule.eq_sign _ q4 false q36) q37
   have q44 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h => Real.log q2) fun h => Real.log q6))
                                               (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q7) fun h => Tropic.Op.add Mist.kit (Real.log q7) (Real.log q2)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q7) (Real.log q2)) (Real.log q8)) (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q8)))) }) 6 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log q7) (Real.log q2)) (Real.log q8)) 21 rfl rfl
   have q55 := fun (q1 : ¬q2 = 1) => have q29 := (fun (q25 : Tropic.Good Mist.kit true false q26) => have q28 := (@Iff.mpr (q2 = 1) (Tropic.Good Mist.kit false false q26) (Tropic.Op.eqSub Mist.kit q2 q4)
     (Tropic.Step.sign_zero _ _ q25 q27) :); (q1 q28 :) :); have q34 := (fun (q24 : Tropic.Good Mist.kit false false q7) => have q31 := (Tropic.Step.prod_sign Mist.kit q7 q2 q8 (@Eq.refl ℝ q8) true false
     (Tropic.Step.of_zero Mist.kit q7 true q24) q30 :); have q33 := (@Iff.mp (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ q4 true q3) (Mist.Rule.bridge_nn q6 q8 true q32 q31) :);
     (Mist.Rule.bridge_pn q2 q4 true q29 q33 q30 :) :); have q41 := (fun (q35 : Tropic.Good Mist.kit false false q2) => have q39 := (Tropic.Step.prod_sign _ _ _ q8 rfl _ _ q38 (Tropic.Step.of_zero Mist.kit q2 true q35) :);
     have q40 := (@Iff.mp (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ q4 true q3) (Mist.Rule.bridge_nn q6 q8 true q32 q39) :); (Mist.Rule.bridge_pn q2 q4 true q29 q40 q30 :) :);
     have q42 := (Tropic.Step.prod_nz Mist.kit q7 q2 q8 rfl q34 q41 :); have q43 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) (Real.log q2)) (Real.log q8)) false
     (Mist.Rule.log_mul _ _ _ rfl q42) :); have q47 := (fun (q45 : Tropic.Good Mist.kit true true q6) => Mist.Rule.bridge_pn q2 q4 true q29 (@Iff.mp _ _ (Mist.Rule.eq_sign _ q4 true q3) q45) q30 :);
     have q48 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q16 (Mist.Rule.bridge_lr q6 q8 false q32 q47) :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q44 q43) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 8))) q48 :); have q53 := (fun (q50 : Tropic.Good Mist.kit true true q2) => have q51 := (Tropic.Step.prod_sign _ _ _ q8 rfl _ _ q38 q50 :); have q52 := (@Iff.mp (Tropic.Good Mist.kit true true q6)
     (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ q4 true q3) (Mist.Rule.bridge_nn q6 q8 true q32 q51) :); (Mist.Rule.bridge_pn q2 q4 true q29 q52 q30 :) :);
     (Tropic.Lin.finish Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h => Real.log q2) fun h => Real.log q6))
                                      (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q7) fun h => Tropic.Op.add Mist.kit (Real.log q7) (Real.log q2)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit
        (Tropic.Op.add Mist.kit (Real.log q7) (Real.log q2)) (Real.log q8)) (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q8)))) }) true q5 false (Tropic.Pack.spot (Nat.pow 21 0))
        (@Tropic.spot_intro _ _ 0 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot
        (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 21 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q49) 0 (@Tropic.checked _ _ _ 21 rfl rfl) (Mist.Rule.bridge_sr q2 q4 false q29 q53) :)
   exact Classical.byContradiction q55)

end Jets

namespace Arena

open Jets

variable {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]
    {A : Arena E u K} {p : Nat.Primes} {z : Pt} {d : ℕ}

def Need (A : Arena E u K) (p : Nat.Primes) : Prop := p = A.p ∨ A.Hot p

lemma need (A : Arena E u K) : A.Need A.p := Or.inl rfl

lemma Need.good (hp : A.Need p) : E.Good p := by
  rcases hp with rfl|h
  · exact A.p_good
  · exact A.exc_good p h.1

lemma avoid_iff :
    A.Avoid z ↔ ∀ (p : Nat.Primes), A.Need p → ∀ (e : ℂ ≃+* Cp p) (d : ℕ), Dyad d →
      E.rho (.fin e) (d • z) = 1 := by
  constructor
  · rintro h p hp e d ⟨k,rfl⟩
    simpa only [E.delta_good e hp.good] using h p hp e k
  · intro h p hp e k
    rw [E.delta_good e (Need.good hp)]
    exact h p hp e _ (Dyad.two k)

lemma Avoid.rho (h : A.Avoid z) (hp : A.Need p) (e : ℂ ≃+* Cp p) : E.rho (.fin e) z = 1 := by
  simpa using avoid_iff.mp h p hp e _ (Dyad.two 0)

lemma Avoid.ne (h : A.Avoid z) : z ≠ 0 := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (ℂ ≃+* Cp A.p))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @rho _ _ _ qi1 qi2 _ _ _ h (@need E u _ qi1 qi2 A) e
   have q3 := Mist.Rule.eq_sign _ (Tropic.Step.one Mist.kit) true q2
   have q6 := And.right (Model.rho_basic E.toModel (World.fin e) z)
   have q10 := fun (q1 : ¬z ≠ 0) => have q5 := (fun (q4 : ¬z = 0) => q1 (Iff.mpr (Iff.refl (¬z = 0)) q4) :); have q7 := (Iff.mpr (And.right q6) (Classical.byContradiction q5) :); have q8 := (Tropic.Step.of_zero Mist.kit (Model.rho E.toModel
     (World.fin e) z) true q7 :); have q9 := (@Iff.mp (Tropic.Good Mist.kit true true (Model.rho E.toModel (World.fin e) z)) (Tropic.Good Mist.kit true true (Tropic.Step.one Mist.kit)) q3 q8 :); (Tropic.Step.pos_one _ q9 :)
   exact Classical.byContradiction q10)

lemma Avoid.dyad (h : A.Avoid z) (hd : Dyad d) : A.Avoid (d • z) :=
  avoid_iff.mpr fun p hp e _ hn => by
    rw [← mul_smul]
    exact avoid_iff.mp h p hp e _ (hn.mul hd)

lemma Avoid.grid (h : A.Avoid z) (hd : Dyad d) {Q} (hg : Q ∈ grid d) :
    A.Avoid (z+Q) :=
  avoid_iff.mpr fun p hp e n hn => by
    have he : E.rho (.fin e) (d • n • (z+Q)) = 1 := by
      rw [smul_comm d n, smul_add d, mem_grid.mp hg, add_zero]
      exact avoid_iff.mp (h.dyad hd) p hp e n hn
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Model.rho E.toModel (World.fin e) (n • (z + Q))
     let q3 := Real.log q2
     let q4 : ℝ := Tropic.Step.one Mist.kit
     let q5 : ℝ := Tropic.Op.sub Mist.kit q3 (Real.log q4)
     let q6 := Model.rho E.toModel (World.fin e) (d • n • (z + Q))
     let q7 := World.loss (World.fin e) (Nat.cast d)
     let q8 : ℝ := Tropic.Op.mul Mist.kit q7 q2
     have q9 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h => q3) fun h => Real.log q6))
                                                (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q7) fun h => Tropic.Op.add Mist.kit (Real.log q7) q3) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit
       (Tropic.Op.add Mist.kit (Real.log q7) q3) (Real.log q8)) (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q8)))) }) 0 q5 21 rfl rfl
     have q10 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h => q3) fun h => Real.log q6))
                                                 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q7) fun h => Tropic.Op.add Mist.kit (Real.log q7) q3) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit
       (Tropic.Op.add Mist.kit (Real.log q7) q3) (Real.log q8)) (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q8)))) }) 1 (Real.log q4) 21 rfl rfl
     have q11 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h => q3) fun h => Real.log q6))
                                                 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q7) fun h => Tropic.Op.add Mist.kit (Real.log q7) q3) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit
       (Tropic.Op.add Mist.kit (Real.log q7) q3) (Real.log q8)) (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q8)))) }) 2 q3 21 rfl rfl
     have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow Mist.kit q3 (Real.log q4))
     have q13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ _ 3 _ 21 rfl rfl) _ _ q10 (@Mist.Rule.eq_log q6 q4 he)) _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 4 _ 21 rfl rfl) q3 _ q11 _ _
       (@Tropic.spot_intro _ _ 5 _ 21 rfl rfl) rfl)
     have q14 := @World.loss_ultra _ (@World.instUltraComplexVFin p e) (Nat.cast d)
     have q15 := Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ _ 4 _ 21 rfl rfl) _ _ q10 (Mist.Rule.eq_log _ q4 q14)
     have q16 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h => q3) fun h => Real.log q6))
                                                 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q7) fun h => Tropic.Op.add Mist.kit (Real.log q7) q3) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit
       (Tropic.Op.add Mist.kit (Real.log q7) q3) (Real.log q8)) (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q8)))) }) 8 (Tropic.Op.sub Mist.kit (Real.log q6)
       (Real.log q8)) 21 rfl rfl
     have q17 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h => q3) fun h => Real.log q6))
                                                 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q7) fun h => Tropic.Op.add Mist.kit (Real.log q7) q3) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit
       (Tropic.Op.add Mist.kit (Real.log q7) q3) (Real.log q8)) (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q8)))) }) 7 (Real.log q8) 21 rfl rfl
     have q18 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h => q3) fun h => Real.log q6))
                                                 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q7) fun h => Tropic.Op.add Mist.kit (Real.log q7) q3) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit
       (Tropic.Op.add Mist.kit (Real.log q7) q3) (Real.log q8)) (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q8)))) }) 3 (Real.log q6) 21 rfl rfl
     have q19 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q8)
     have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q18 q19) _ (Tropic.Lin.rzNeg _ _ _ q15)
     have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 6 _ 21 rfl rfl) _ _ (@Tropic.spot_intro _ _ 7 _ 21 rfl rfl) _ _ (@Tropic.spot_intro _ _ 5 _ 21 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ q20
     have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13) _ q21
     have q23 := Tropic.Step.of_zero Mist.kit (Real.log q4) true Real.log_one
     have q24 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q10 q23)
     let q27 : ℝ := Tropic.Op.sub Mist.kit q2 q4
     have q28 := @Iff.mp (q2 ≤ 1) (Tropic.Good Mist.kit true true q27) (Tropic.Op.leSub Mist.kit q2 q4) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ _ _)))
     have q31 := Model.rho_basic E.toModel (World.fin e) (n • (z + Q))
     have q33 := Model.rho_nsmul E.toModel (World.fin e) d (n • (z + Q))
     have q34 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q8)) (Tropic.Op.leSub Mist.kit q6 q8) q33
     let q40 := Model.rho E.toModel (World.fin e) Q
     have q41 := @Iff.mp (q40 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q40 q4)) (Tropic.Op.leSub Mist.kit q40 q4) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ _ Q)))
     have q43 := fun (q39 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q40 q4 true q41 q39 (@And.left _ _ (@Model.rho_basic _ _ Q))
     have q44 := @Iff.mpr (Tropic.Good Mist.kit true false q7) (Tropic.Good Mist.kit true false q4) (Mist.Rule.eq_sign _ q4 false q14) (Classical.byContradiction q43)
     have q51 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h => q3) fun h => Real.log q6))
                                                 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q7) fun h => Tropic.Op.add Mist.kit (Real.log q7) q3) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit
       (Tropic.Op.add Mist.kit (Real.log q7) q3) (Real.log q8)) (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q8)))) }) 6 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q7) q3) (Real.log q8)) 21 rfl rfl
     have q63 := fun (q1 : ¬q2 = 1) => have q30 := (fun (q26 : Tropic.Good Mist.kit true false q27) => have q29 := (@Iff.mpr (q2 = 1) (Tropic.Good Mist.kit false false q27) (Tropic.Op.eqSub Mist.kit q2 q4)
       (Tropic.Step.sign_zero _ _ q26 q28) :); (q1 q29 :) :); have q37 := (fun (q25 : Tropic.Good Mist.kit false false q7) => have q32 := (Tropic.Step.prod_sign Mist.kit q7 q2 q8 (@Eq.refl ℝ q8) true false
       (Tropic.Step.of_zero Mist.kit q7 true q25) (And.left q31) :); have q35 := (@Iff.mp (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ q4 true he) (Mist.Rule.bridge_nn q6 q8 true q34 q32) :);
       (Mist.Rule.bridge_pn q2 q4 true q30 q35 (And.left q31) :) :); have q48 := (fun (q38 : Tropic.Good Mist.kit false false q2) => have q45 := (Tropic.Step.prod_sign _ _ _ q8 rfl _ _ q44 (Tropic.Step.of_zero Mist.kit q2 true q38) :);
       have q46 := (@Iff.mp (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ q4 true he) (Mist.Rule.bridge_nn q6 q8 true q34 q45) :); (Mist.Rule.bridge_pn q2 q4 true q30 q46 (And.left q31) :) :);
       have q49 := (Tropic.Step.prod_nz Mist.kit q7 q2 q8 rfl q37 q48 :); have q50 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) q3) (Real.log q8)) false (Mist.Rule.log_mul _ _ _ rfl q49) :);
       have q54 := (fun (q52 : Tropic.Good Mist.kit true true q6) => Mist.Rule.bridge_pn q2 q4 true q30 (@Iff.mp _ _ (Mist.Rule.eq_sign _ q4 true he) q52) (And.left q31) :); have q55 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q16
       (Mist.Rule.bridge_lr q6 q8 false q34 q54) :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q51 q50) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q55 :);
       have q61 := (fun (q57 : Tropic.Good Mist.kit true true q2) => have q58 := (Tropic.Step.prod_sign _ _ _ q8 rfl _ _ q44 q57 :); have q59 := (@Iff.mp (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q4)
       (Mist.Rule.eq_sign _ q4 true he) (Mist.Rule.bridge_nn q6 q8 true q34 q58) :); (Mist.Rule.bridge_pn q2 q4 true q30 q59 (And.left q31) :) :);
       (Tropic.Lin.finish Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h => q3) fun h => Real.log q6))
                                        (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q7) fun h => Tropic.Op.add Mist.kit (Real.log q7) q3) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit
          (Tropic.Op.add Mist.kit (Real.log q7) q3) (Real.log q8)) (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q8)))) }) true q5 false (Tropic.Pack.spot (Nat.pow 21 0))
          (@Tropic.spot_intro _ _ 0 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6))
          (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q56) 0 (@Tropic.checked _ _ _ 21 rfl rfl) (Mist.Rule.bridge_sr q2 q4 false q30 q61) :)
     exact Classical.byContradiction q63)

lemma avoid_fifteen (A : Arena E u K) : A.Avoid A.b15 :=
  avoid_iff.mpr fun _ _ e _ hd => rho_fifteen E e (hd.fifteen A.b15_order)

end Arena

end OAI.NumberTheory.ShaFiniteness
