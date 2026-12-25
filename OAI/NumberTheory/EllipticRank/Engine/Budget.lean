-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Engine.Support

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

/-- Limits for using source tags, sensors and coefficients. -/
structure Budget (G : Scale) (s : AlphabetH) where
  source : Tag s → Prop
  sense {a : Target s} : Sensor a → Prop
  pool (k : Tag s) (a : Target s) : AddSubgroup (Coef k a)
  closed {k a} {I : NSA.Obj.{0}} [G.Small I] (S : HFinset I) (z : I ⟶ᵢ coefs k a) :
    (∀ i, z i ∈ pool k a) → Coef.sum S z ∈ pool k a

namespace Budget

variable {s : AlphabetH} {a b : Target s}
variable {G : Scale} (B : Budget G s)

def OpenKey (j : Key s) := B.source j.tag ∧ G.Mod j.time

set_option maxHeartbeats 4000000 in
theorem openKey_rename (f : Socket s) {d} (md : G.Mod d) (j : Key s) :
    B.OpenKey (j.rename f d) ↔ B.OpenKey j := by
  simp only [OpenKey,Key.tag_rename, Key.time_rename]
  exact and_congr_right fun _ => by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 := Key.time j + d
                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                     let q6 := Tropic.Step.one q5
                                     have q12 := fun (q10 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q10)
                                     let q14 := Tropic.Step.two q5
                                     have q15 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => d) fun h => Key.time j) }) 3 (Key.time j) 7 rfl rfl
                                     have q16 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => d) fun h => Key.time j) }) 2 d 7 rfl rfl
                                     have q17 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => d) fun h => Key.time j) }) 1 q2 7 rfl rfl
                                     have q18 := Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 (@Eq.refl (Obj.El (fixed ℝ)) q2)
                                     have q19 := Tropic.Lin.ofZero _ _ false (Key.time j) _ (Tropic.Lin.rzNeg _ _ _ q18)
                                     have q28 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => d) fun h => Key.time j) }) 0 q6 7 rfl rfl
                                     have q50 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => d) fun h => Key.time j) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                     have q52 := fun (q1 : ¬(Scale.Mod G q2 ↔ Scale.Mod G (Key.time j))) => have q32 := (fun (q3 : Tropic.Cmp q5 (Scale.v G) q2 q6) => have q9 := (fun (q7 : Tropic.Cmp q5 (Scale.v G) (Key.time j) q6) =>
                                       have q8 := (Tropic.Op.iffPos (Scale.Mod G q2) (Scale.Mod G (Key.time j)) q3 q7 :); (q1 q8 :) :); have q23 := (fun (q20 : Tropic.Cmp q5 q14 (Key.time j) d) => have q21 := (Tropic.Mag.plus _ _ _ _
                                       (@Tropic.Mag.weak q5 _ _ _ d _ q16 q6 _ (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) md (@Tropic.Step.cmp_link q5 q14 _ d q20 (@Tropic.Step.cmp_z q5 _ _ q6 q9)) (@Tropic.Mag.rootMark q5 _)) _
                                       (@Tropic.Mag.weak q5 _ _ q14 _ _ q15 d _ q16 q20 (@Tropic.Step.cmp_z q5 _ _ q6 q9) (@Tropic.Mag.twoMark q5 _)) :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                       (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) _ _ q15 q9 q12 _ q21 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q22 :) :); have q26 := (fun (q13 : ¬Tropic.Cmp q5 q14 (Key.time j) q2) =>
                                       have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q16 q23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))
                                       (Tropic.Lin.ofSmall _ _ false _ true _ _ q17 q13) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q19 _ q24) 0
                                       (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q9) :) :); have q27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) (Tropic.Step.cmp_z _ _ _ _ q9) :);
                                       have q29 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ q28 q3 q27 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q30 := (Tropic.Mag.plus _ _ _ _ q29 _ (@Tropic.Mag.weak q5 _ _ q14 _ _ q15 q2 _ q17
                                       (Classical.byContradiction q26) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.twoMark q5 _)) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) _ _
                                       (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) q9 q12 _ q30 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q31 :) :); have q37 := (fun (q35 : ¬Tropic.Cmp q5 (Scale.v G) (Key.time j) q6) =>
                                       have q36 := (Tropic.Op.iffNeg (Scale.Mod G q2) (Scale.Mod G (Key.time j)) q32 q35 :); (q1 q36 :) :); have q42 := (fun (q34 : Tropic.Cmp q5 q14 q2 (Key.time j)) =>
                                       have q38 := (Tropic.Step.cmp_link _ _ _ _ q34 (Tropic.Step.cmp_z _ _ _ _ q32) :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ q28 (Classical.byContradiction q37) q38 (Tropic.Mag.rootMark q5
                                       (Scale.v G)) :); have q40 := (Tropic.Mag.plus _ _ _ _ q39 _ (@Tropic.Mag.weak q5 _ _ q14 q2 _ q17 _ _ q15 q34 (Tropic.Step.cmp_z _ _ _ _ q32) (@Tropic.Mag.twoMark q5 _)) :);
                                       have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ q28 _ _ q17 q32 q12 _ q40 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q41 :) :); have q46 := (fun (q33 : ¬Tropic.Cmp q5 q14 q2 d) =>
                                       have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q15 q42) (Tropic.Pack.spot (Nat.pow 7 2))
                                       (Tropic.Lin.ofSmall _ _ false _ false _ _ q16 q33) :); have q44 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (Tropic.Lin.rzNeg _ _ _ q18)) _ q43 :);
                                       (Tropic.Lin.finish _ _ _ _ false _ q17 _ q44 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q32) :) :); have q47 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q46)
                                       (Tropic.Step.cmp_z _ _ _ _ q32) :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ q28 md q47 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q49 := (Tropic.Mag.plus _ _ _ _ q48 _
                                       (@Tropic.Mag.weak q5 _ _ q14 q2 _ q17 d _ q16 (Classical.byContradiction q46) (Tropic.Step.cmp_z _ _ _ _ q32) (@Tropic.Mag.twoMark q5 _)) :);
                                       have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ q28 _ _ q17 q32 q12 _ q49 q50 :); (Tropic.Mag.finish _ _ q51 :)
                                     exact Classical.byContradiction q52)

def Fits (t : HFinset (keys s)) := G.Light t ∧ ∀ j ∈ t, B.OpenKey j

theorem fits_bot : B.Fits ⊥ := ⟨light_bot, by simp⟩

theorem fits_sup {t r} (h : B.Fits t) (k : B.Fits r) : B.Fits (t ⊔ r) :=
  ⟨light_sup h.1 k.1, fun j m => (mem_sup.mp m).elim (h.2 j) (k.2 j)⟩

theorem fits_down {t r} (h : B.Fits t) (l : r ≤ t) : B.Fits r :=
  ⟨light_mono h.1 l,fun j m => h.2 j (l m)⟩

theorem fits_splice {I : NSA.Obj} (t : HFinset I) (f : I ⟶ᵢ HFinset (keys s)) (h : G.Light t)
    (k : ∀ i ∈ t, B.Fits (f i)) : B.Fits (splice t f) := by
  refine ⟨light_splice h (fun i m => (k i m).1),fun j m => ?_⟩
  obtain ⟨i,mi,mj⟩ := mem_splice.mp m
  exact (k i mi).2 j mj

/-- Admissible expression. Includes small support and moderate times. -/
def Good (x : Expr a) :=
  B.Fits x.support ∧ ∀ k t i, x.row k t i ∈ B.pool _ _

@[simp] theorem good_zero : B.Good (0 : Expr a) := by
  simp [Good, B.fits_bot]

variable {B} {x y : Expr a}

namespace Good

theorem add (hx : B.Good x) (hy : B.Good y) : B.Good (x+y) :=
  ⟨B.fits_down (B.fits_sup hx.1 hy.1) (x.support_add y),
    fun k t i => by rw [Expr.row_add]; exact add_mem (hx.2 ..) (hy.2 ..)⟩

theorem neg (hx : B.Good x) : B.Good (-x) :=
  ⟨by rw [Expr.support_neg]; exact hx.1,
    fun k t i => by rw [Expr.row_neg]; exact neg_mem (hx.2 ..)⟩

theorem sub (hx : B.Good x) (hy : B.Good y) : B.Good (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem cut (hx : B.Good x) (U) : B.Good (cut U ⋆ₑ x) := by
  refine ⟨B.fits_down hx.1 (x.support_cut U), fun k t i => ?_⟩
  rw [Expr.row_cut]
  split
  · exact hx.2 ..
  · simp

theorem post (hx : B.Good x) (f) {d} (md : G.Mod d) : B.Good (post f d ⋆ₑ x) := by
  refine ⟨⟨light_of_card hx.1.1 (x.card_post _ _),fun j m => ?_⟩,fun k t i => ?_⟩
  · obtain ⟨u,h,rfl⟩ := (x.mem_post ..).mp m
    exact (B.openKey_rename _ md u).mpr (hx.1.2 _ h)
  by_cases h : i ∈ f.range
  · obtain ⟨_,rfl⟩ := f.mem_range.mp h
    rw [Expr.row_post]
    exact hx.2 ..
  · rw [Expr.row_post_off _ _ _ _ _ _ h]
    exact zero_mem _

theorem peek (hx : B.Good x) (f) : B.Good (peek f ⋆ₑ x) := by
  refine ⟨⟨light_of_card hx.1.1 (x.card_peek _),fun j m => ?_⟩,fun k t i => ?_⟩
  · exact (B.openKey_rename f (d := 0) (by (set_option backward.isDefEq.respectTransparency false in
                                            have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                            have q4 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                            have q6 := fun (q1 : ¬Scale.Mod G 0) => Tropic.Step.cmp_z q3 (Scale.v G) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                                            exact Classical.byContradiction q6)) j).mp (hx.1.2 _ ((x.mem_peek _).mp m))
  · rw [Expr.row_peek]
    exact hx.2 ..

theorem map (hx : B.Good x) (w : WireMap a b)
    (h : ∀ k z, z ∈ B.pool k a → w.mapCoef z ∈ B.pool k b) : B.Good (w.map x) :=
  ⟨B.fits_down hx.1 (x.support_map w),
    fun _ _ _ => by rw [Expr.row_map]; exact h _ _ (hx.2 ..)⟩

end Good

variable (B)

theorem good_sum {I : NSA.Obj.{0}} [G.Small I] (t : HFinset I) (z : I ⟶ᵢ exprs a)
    (h : ∀ i, B.Good (z i)) : B.Good (Expr.sum t z) := by
  constructor
  · refine B.fits_down ?_ (Expr.support_sum t z)
    refine B.fits_splice _ _ inferInstance fun i _ => ?_
    rw [opack_apply]
    · exact (h i).1
    · exact fun I_1 => plot_fun (α := fun i => Obj.El I) (β := fun i x => Obj.El (HFinset (keys s))) fun J r x a_1 => Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Target ρ.2) × Alphabet.Expr ρ.1.2 ρ.2) (fun ρ =>
        Finset (Alphabet.Key ρ.1.1.2)) (fun ρ => @DFinsupp.support _ (fun k => Alphabet.Coef ρ.1.1.2 k.tag ρ.1.2) (fun a b => Classical.propDecidable (a = b)) _ (fun i x => instDecidableNot (dp := Classical.propDecidable (x = 0))) ρ.2)
        (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Target ρ.2) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Target ρ.2) (targets s)
      (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) a) J) (Plot.app (α := fun i => Obj.El I) (β := fun i x => Obj.El (exprs a)) (legal_ieval_const z J) (x := fun i => x i) ‹Plot (α := fun i =>
      Obj.El I) (S := internalSpace Dyn) x›))
  · intro k d j
    rw [Expr.row_sum]
    apply B.closed
    intro i
    rw [opack_apply]
    · exact (h i).2 ..
    · exact fun I_1 => plot_fun (α := fun i => Obj.El I) (β := fun i x => Coef k a) fun J r x a_1 => Transfer.Prog.plot_read
        ((ρ : (_ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Target ρ.2) × Alphabet.Expr ρ.1.2 ρ.2) × Alphabet.Tag ρ.1.1.2) × ℝ) × Alphabet.Store ρ.1.1.1.1.2) (fun ρ => Alphabet.Coef ρ.1.1.1.1.1.2
        (Alphabet.Key.tag { tag := ρ.1.1.2, time := ρ.1.2, store := ρ.2 }) ρ.1.1.1.1.2) (fun ρ => ρ.1.1.1.2 { tag := ρ.1.1.2, time := ρ.1.2, store := ρ.2 }) (Transfer.Prog.plot_push
      ((_ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Target ρ.2) × Alphabet.Expr ρ.1.2 ρ.2) × Alphabet.Tag ρ.1.1.2) × ℝ) (fun ρ => Alphabet.Store ρ.1.1.1.1.2) (Transfer.Prog.plot_push
      ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Target ρ.2) × Alphabet.Expr ρ.1.2 ρ.2) × Alphabet.Tag ρ.1.1.2) (fun ρ => ℝ) (Transfer.Prog.plot_push
      ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Target ρ.2) × Alphabet.Expr ρ.1.2 ρ.2) (fun ρ => Alphabet.Tag ρ.1.1.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Target ρ.2) (fun ρ =>
      Alphabet.Expr ρ.1.2 ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Target ρ.2) (targets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) a) J) (Plot.app
      (α := fun i => Obj.El I) (β := fun i x => Obj.El (exprs a)) (legal_ieval_const z J) (x := fun i => x i) ‹Plot (α := fun i => Obj.El I) (S := internalSpace Dyn) x›)) (legal_auto k J)) (legal_auto d J)) (legal_auto j J))

def Safe (c : Claim s) :=
  B.sense c.sensor ∧ G.Mod c.offset ∧ B.Good c.expr

@[simp] theorem safe_see (r : Sensor a) (d) (x) :
    B.Safe (see r d x) ↔ B.sense r ∧ G.Mod d ∧ B.Good x :=
  Claim.has_see (P := fun _ r d x => B.sense r ∧ G.Mod d ∧ B.Good x)

/-- Admissible guard. Includes small size and moderate offsets. -/
def Ok (g : Guard s) :=
  G.Light g ∧ ∀ c ∈ g, B.Safe c

@[simp] theorem ok_bot : B.Ok ⊥ := ⟨light_bot,by simp⟩

@[simp] theorem ok_only (c : Claim s) : B.Ok {c} ↔ B.Safe c := by
  simp [Ok, show G.Light ({c} : Guard s) from inferInstance]

variable {B} {g h : Guard s}

theorem see_ok {r : Sensor a} {d} (hr : B.sense r) (md : G.Mod d) (hx : B.Good x) :
    B.Ok {see r d x} := by
  simpa using And.intro hr (And.intro md hx)

namespace Ok

theorem sup (hg : B.Ok g) (hh : B.Ok h) : B.Ok (g ⊔ h) :=
  ⟨light_sup hg.1 hh.1,fun c m => (mem_sup.mp m).elim (hg.2 c) (hh.2 c)⟩

theorem down (hg : B.Ok g) (l : h ≤ g) : B.Ok h :=
  ⟨light_mono hg.1 l,fun c m => hg.2 c (l m)⟩

theorem load (hg : B.Ok g) (u : Op s)
    (h : ∀ a (x : Expr a), B.Good x → B.Good (u ⋆ₑ x)) :
    B.Ok (u ▷ g) := by
  refine ⟨light_of_card hg.1 ?_,fun c m => ?_⟩
  · classical
    (suffices q0 : ∀ {s : Alphabet} (u : Alphabet.Op s) {g : Finset (Alphabet.Claim s)}, Finset.card (Alphabet.Op.load u g) ≤ Finset.card g from (by
        set_option backward.isDefEq.respectTransparency false in
        have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q31 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Alphabet.Op (q2 (q4.run i)))
          (q6 : Rep q4.stage u q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (claims s) _ (fun i => Alphabet.Claim (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ s q2 q3 q4))) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Finset ρ.2) _ _ q7 :); have q29 := (fun (q9 : Reidx q4.stage) (q10 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q2 (q4.run (q9.run i))))) (q11 : Rep q9.stage g q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
          Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q4) q9) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q12 :);
          have q14 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (claims s) _ (fun i => Alphabet.Claim (q2 (q4.run (q9.run i)))) (@Transfer.Prog.models_empty q9.stage) q13 :);
          have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Op ρ.2) (ops s) _ u _ (fun i => q5 (q9.run i)) q12 (Rep.reidx q6 q9) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2)) (HFinset
          (claims s)) _ g _ q10 q15 q11 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@Op.load._proof_1 s u g) _ q16 :); have q18 := (@Transfer.Prog.models_push q9.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) (HFinset
          (claims s)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (claims s)) (Op.load u g) (fun i => ⟨PUnit.unit, Alphabet.Claim (q2 (q4.run (q9.run i)))⟩) (fun i => Alphabet.Op.load
          (q5 (q9.run i)) (q10 i)) q14 q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 (claims s) (Op.load u g)) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card
          (Op.load u g)) _ (fun i => Finset.card (Alphabet.Op.load (q5 (q9.run i)) (q10 i))) (@Transfer.Prog.models_empty q9.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset
          (claims s)) _ g _ q10 q14 q11 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 (claims s) g) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card g) _ (fun i =>
          Finset.card (q10 i)) q20 q22 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q23 :); have q27 := (fun (q25 : ShelfModel.Sample) => @q0 (q2 (q4.run (q9.run q25))) (q5 (q9.run q25)) (q10 q25) :);
          (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q24 q27) :) :); (Transfer.discharge _ _ (HFinset (claims s)) _ _ q8 q29 :) :); (Transfer.discharge _ _ (ops s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q33 :)
        exact Transfer.doneClose _ _ q35); clear s B g load hg u h; intro s u g); exact Finset.card_image_le
  · obtain ⟨c,k,rfl⟩ := u.mem_load.mp m
    obtain ⟨_,_,_,_,rfl⟩ := Claim.form c
    have t := hg.2 _ k
    rw [safe_see] at t
    rw [Op.run_see,safe_see]
    exact ⟨t.1,t.2.1,h _ _ t.2.2⟩

theorem cut (hg : B.Ok g) (U) : B.Ok (cut U ▷ g) :=
  hg.load _ fun _ _ hx => hx.cut _

theorem post (hg : B.Ok g) (f) {d} (md : G.Mod d) : B.Ok (post f d ▷ g) :=
  hg.load _ fun _ _ hx => hx.post _ md

theorem shift (hg : B.Ok g) {d} (md : G.Mod d) : B.Ok (g.shift d) := by
  refine ⟨light_of_card hg.1 ?_,fun c m => ?_⟩
  · classical
    (suffices q0 : ∀ {s : Alphabet} {d : ℝ} {g : Finset (Alphabet.Claim s)}, Finset.card (Alphabet.Guard.shift d g) ≤ Finset.card g from (by
        set_option backward.isDefEq.respectTransparency false in
        let q6 := claims s
        have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q6 _ (fun i =>
          Alphabet.Claim (q2 i)) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q9 :); have q31 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 d q4) => have q30 := (fun
          (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (q2 (q11.run i)))) (q13 : Rep q11.stage g q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q6 _ (fun i =>
          Alphabet.Claim (q2 (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q11.stage)
          (@Rep.reidx q1 _ _ s q2 q3 q11))) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :);
          have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q4 (q11.run i)) q15 (Rep.reidx q5 q11) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim ρ.1.2))
          (HFinset q6) _ g _ q12 q16 q13 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@Guard.shift._proof_1 s g d) _ q17 :); have q19 := (@Transfer.Prog.models_push q11.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2)
          (HFinset q6) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q6) (Guard.shift g d) (fun i => ⟨PUnit.unit, Alphabet.Claim (q2 (q11.run i))⟩) (fun i => Alphabet.Guard.shift (q4
          (q11.run i)) (q12 i)) q14 q18 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 q6 (Guard.shift g d)) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card
          (Guard.shift g d)) _ (fun i => Finset.card (Alphabet.Guard.shift (q4 (q11.run i)) (q12 i))) (@Transfer.Prog.models_empty q11.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2)
          (HFinset q6) _ g _ q12 q14 q13 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 q6 g) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card g) _ (fun i => Finset.card
          (q12 i)) q21 q23 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q24 :); have q28 := (fun (q26 : ShelfModel.Sample) => @q0 (q2 (q11.run q26)) (q4 (q11.run q26)) (q12 q26) :); (Transfer.doneBase q11.stage _
          (Transfer.finish _ _ q25 q28) :) :); (Transfer.discharge _ _ (HFinset q6) _ _ q10 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q31 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q33 :)
        exact Transfer.doneClose _ _ q35); clear s B g shift hg d md; intro s d g); exact Finset.card_image_le
  · obtain ⟨c,k,rfl⟩ := (g.mem_shift _).mp m
    obtain ⟨_,_,_,_,rfl⟩ := Claim.form c
    have t := hg.2 _ k
    rw [safe_see] at t
    rw [shift_see,safe_see]
    exact ⟨t.1,t.2.1.add md,t.2.2⟩

theorem move (hg : B.Ok g) (f) {d} (md : G.Mod d) : B.Ok (g.move f d) :=
  (hg.post _ md).shift md

end Ok

variable (B)

theorem ok_splice {I : NSA.Obj} (t : HFinset I) (f : I ⟶ᵢ HFinset (claims s))
    (l : G.Light t) (h : ∀ i ∈ t, B.Ok (f i)) : B.Ok (splice t f) := by
  refine ⟨light_splice l (fun i m => (h i m).1),fun c m => ?_⟩
  obtain ⟨i,mi,j⟩ := mem_splice.mp m
  exact (h i mi).2 c j

theorem ok_gather {I : NSA.Obj} [G.Small I] (f : I ⟶ᵢ HFinset (claims s))
    (h : ∀ i, B.Ok (f i)) : B.Ok (gather f) := by
  have := G.small_hFinite I
  rw [gather_splice]
  exact B.ok_splice _ _ inferInstance (fun i _ => h i)

end Budget
