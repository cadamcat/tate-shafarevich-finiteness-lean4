-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Horn

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
variable {H : Scale} {κ' : HX.Sig H} {C' : HX H κ'} {D : Lab C'}
variable {p : G.R} {q : H.R}

structure Green {L : Type*} [Lattice L] [BoundedOrder L] (a a' b b' c : L) : Prop where
  left : IsCompl a a'
  right : IsCompl b b'
  ports : Ports a b b'
  horn : a ⊓ b ≤ c

theorem green {L : Type*} [Lattice L] [BoundedOrder L] {a a' c : L}
    (h : IsCompl a a') (k : a ≤ c) : Green a a' a a' c :=
  ⟨h,h,by simp [Ports], by simpa⟩

abbrev Go (p : G.R) (a a' b b' c : E.Cut) :=
  Green (wall p a) (wall p a') (wall p b) (wall p b') (wall p c)

/-- Through-tier logic transfer, with length budget L. -/
structure Cable (E : Lab C) (p : G.R) (D : Lab C') (q : H.R) (L : ℝˢ) where
  aligned : p.val ≼ₐ[q.val] 1 ∧ q.val ≼ₐ[p.val] 1
  link : E.Cut → D.Cut → Prop
  top : link ⊤ ⊤
  bot : link ⊥ ⊥
  budget : 0 ≤ L ∧ L ≼ₐ[p.val] 1
  len {a u} : link a u → u.dim.val ≤ₐ[p.val] L * a.dim.val
  go : ∀ {a a' b b' c u u' v v' w}, link a u → link a' u' → link b v → link b' v' →
    link c w → Go p a a' b b' c → Go q u u' v v' w

namespace Cable

variable {L : ℝˢ} {F : Bay E p} {P : Cable E p D q L}
variable {X X' Y Y' Z Z' : E.Ray} {U U' V V' W W' : D.Ray}

theorem complementary {a a'} {u u'} (x : P.link a u) (y : P.link a' u')
    (h : IsCompl (wall p a) (wall p a')) :
    IsCompl (wall q u) (wall q u') :=
  (P.go x y x y x (green h le_rfl)).left

theorem mono {a a' c} {u u' w} (x : P.link a u) (y : P.link a' u') (z : P.link c w)
    (h : IsCompl (wall p a) (wall p a')) (le : wall p a ≤ wall p c) :
    wall q u ≤ wall q w := by
  simpa using (P.go x y x y z (green h le)).horn

theorem congr {a a' c} {u u' w} (x : P.link a u) (y : P.link a' u') (z : P.link c w)
    (h : IsCompl (wall p a) (wall p a')) (e : wall p a = wall p c) :
    wall q u = wall q w :=
  le_antisymm (mono x y z h e.le) (mono z y x (e ▸ h) e.ge)

/-- Ray transport (bits linked). -/
structure Wire (P : Cable E p D q L) (X : E.Ray) (U : D.Ray) : Prop where
  src : X.Whole p
  dst : U.Whole q
  cut (i : ℤˢ) : P.link (X.cut i) (U.cut i)

/-- Wave transport. -/
structure Twin (P : Cable E p D q L) (F : Bay E p) (X X' : E.Ray) (U U' : D.Ray) : Prop where
  wave : F.Wave X X'
  fst : P.Wire X U
  snd : P.Wire X' U'

namespace Twin

theorem symm (x : P.Twin F X X' U U') : P.Twin F X' X U' U :=
  ⟨x.wave.symm,x.snd,x.fst⟩

/-- Equality transport: the asymmetric version,
to allow establishing covariance. -/
theorem eq (x : P.Twin F X X' U U') (y : P.Wire Y V) (e : X ≈ᵣ[p] Y) : U ≈ᵣ[q] V :=
  Ray.near_of_high x.fst.dst y.dst (fun i =>
    congr (x.fst.cut i) (x.snd.cut _) (y.cut i) (x.wave.compl i)
      (e.high x.fst.src.integral y.src.integral i))

theorem compl (x : P.Twin F X X' U U') : Ray.OppBits q U U' :=
  fun i => complementary (x.fst.cut i) (x.snd.cut _) (x.wave.compl i)

theorem green (x : P.Twin F X X' U U') (y : P.Twin F Y Y' V V')
    {c w} (z : P.link c w) (i j : ℤˢ) (le : X.high p i ⊓ Y.high p j ≤ wall p c) :
    Green (U.high q i) (U'.high q (1-i)) (V.high q j) (V'.high q (1-j)) (wall q w) :=
  P.go (x.fst.cut i) (x.snd.cut _) (y.fst.cut j) (y.snd.cut _) z
    ⟨x.wave.compl i,y.wave.compl j,x.wave.split y.wave i j,le⟩

theorem split (x : P.Twin F X X' U U') (y : P.Twin F Y Y' V V') :
    Ray.SplitBits q U V V' :=
  fun i j => (x.green y (x.fst.cut i) i j inf_le_left).ports

theorem horn (x : P.Twin F X X' U U') (y : P.Twin F Y Y' V V') (z : P.Wire Z W)
    (h : Ray.Horn p X Y Z) : Ray.Horn q U V W :=
  fun i j => (x.green y (z.cut _) i j (h i j)).horn

end Twin

/-- Induced calibrated system on transported waves. -/
def bay (P : Cable E p D q L) (F : Bay E p) : Bay D q where
  seed U U' := ∃ X X', P.Twin F X X' U U'
  symm := by rintro _ _ ⟨_,_,h⟩; exact ⟨_,_,h.symm⟩
  mild := by rintro _ _ ⟨_,_,h⟩; exact h.fst.dst.mild
  splits := by
    rintro _ _ _ _ ⟨_,_,x⟩ ⟨_,_,y⟩
    exact Ray.split_of_bits y.compl (x.split y) y.fst.dst y.snd.dst x.fst.dst

theorem Twin.out (x : P.Twin F X X' U U') : (P.bay F).Wave U U' :=
  ⟨(P.bay F).beam ⟨_,_,x⟩,x.fst.dst,x.snd.dst⟩

theorem Twin.add (x : P.Twin F X X' U U') (y : P.Twin F Y Y' V V')
    (z : P.Twin F Z Z' W W') (e : X + Y ≈ᵣ[p] Z) :
    U + V ≈ᵣ[q] W := by
  obtain ⟨h,k⟩ := (x.wave.add_iff y.wave z.wave).mp e
  exact (x.out.add_iff y.out z.out).mpr ⟨x.horn y z.fst h,x.symm.horn y.symm z.snd k⟩

theorem _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.cut_zero (t : ℝˢ) :
    (0:E.Ray).cut t = if t ≤ 0 then ⊤ else ⊥ := by
  ext w
  split_ifs <;> simp_all only [_root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bit_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.cut_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.scale_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.zero_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.const_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.top_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bot_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.add_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.bend_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.shift_val,Flag.cut_zero,↓reduceIte]

theorem Wire.zero : P.Wire 0 0 :=
  ⟨.zero,.zero,fun i => by
    rw [Ray.cut_zero,Ray.cut_zero]; split; exact P.top; exact P.bot⟩

theorem Twin.zero : P.Twin F 0 0 0 0 := ⟨.zero,.zero,.zero⟩

/-- Common radius exists. -/
theorem Wire.box (x : P.Wire X U) :
    ∃ r : ℤˢ, 0 ≤ r ∧ (r:ℝˢ) ≼ₐ[p.val] 1 ∧ X.ZBox r ∧ U.ZBox r := by
  obtain ⟨r,n,m,a⟩ := x.src
  obtain ⟨s,l,k,b⟩ := x.dst
  rcases le_total r s with h|h
  · exact ⟨s,l,by (set_option backward.isDefEq.respectTransparency false in
                   have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let qq3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }
                   let qq4 := Tropic.Step.one qq3
                   let qq7 := Tropic.Step.cost qq3 (Scale.R.val q)
                   have qq8 := Tropic.spot_intro qq3 ({ base := 7, env := Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => qq7) fun h => qq4) (Tropic.fork qq3 2 (fun h => Scale.R.val q) fun h => hintCast s) }) 1 qq4 7 rfl rfl
                   have qq9 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ qq8)
                   let qq11 := Tropic.Step.two qq3
                   have qq14 := fun (qq12 : Tropic.Good qq3 false false qq7) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq12)
                   have qq16 := Tropic.Mag.ofUnit qq3 ({ base := 7, env := Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => qq7) fun h => qq4) (Tropic.fork qq3 2 (fun h => Scale.R.val q) fun h => hintCast s) }) (Scale.R.val p)
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) qq9
                   have qq21 := Tropic.spot_intro qq3 ({ base := 7, env := Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => qq7) fun h => qq4) (Tropic.fork qq3 2 (fun h => Scale.R.val q) fun h => hintCast s) }) 0 qq7 7 rfl rfl
                   have qq22 := Tropic.spot_intro qq3 ({ base := 7, env := Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => qq7) fun h => qq4) (Tropic.fork qq3 2 (fun h => Scale.R.val q) fun h => hintCast s) }) 2 (Scale.R.val q) 7 rfl rfl
                   have qq26 := Tropic.spot_intro qq3 ({ base := 7, env := Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => qq7) fun h => qq4) (Tropic.fork qq3 2 (fun h => Scale.R.val q) fun h => hintCast s) }) 3 (hintCast s) 7 rfl rfl
                   have qq28 := Tropic.checked qq3 ({ base := 7, env := Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => qq7) fun h => qq4) (Tropic.fork qq3 2 (fun h => Scale.R.val q) fun h => hintCast s) }) (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                   have qq30 := fun (qq1 : ¬Grow (Scale.R.val p) (hintCast s) 1) => have qq5 := (Tropic.Step.cmp_z qq3 (Scale.R.val p) (hintCast s) qq4 qq1 :); have qq6 := (Tropic.Step.cmp_link qq3 (Scale.R.val q) (hintCast s) qq4 k qq5 :);
                     have qq20 := (fun (qq10 : Tropic.Cmp qq3 qq11 qq7 qq4) => have qq15 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq3 _ 0 qq7 7 rfl rfl) _ _ qq8 qq10 qq14 (Tropic.Mag.twoMark qq3 (Scale.R.val p)) :);
                     have qq17 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq3 _ 0 qq7 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq16 _ qq15) (@Tropic.checked qq3 _ _ 7 rfl rfl) :); have qq18 := (Tropic.Mag.weak _ _ _ _ _ _
                     (@Tropic.spot_intro qq3 _ 3 _ 7 rfl rfl) _ _ qq8 k qq5 qq17 :); have qq19 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq8 _ _ (@Tropic.spot_intro qq3 _ 3 _ 7 rfl rfl) qq1 qq6 _ qq18 (@Tropic.checked qq3 _ _ 7 rfl rfl) :);
                     (Tropic.Mag.finish _ _ qq19 :) :); have qq23 := (Tropic.Mag.weak _ _ _ qq11 _ _ qq21 _ _ qq22 (Tropic.Step.cost_ub _ _ qq20) qq14 (Tropic.Mag.twoMark qq3 (Scale.R.val p)) :); have qq24 := (Tropic.Mag.plus _ _ _ _ qq23 _
                     (@Tropic.Mag.weak qq3 _ _ _ _ _ qq22 qq4 _ qq8 (@And.right _ _ (@aligned G κ C H κ' C' E p D q L P)) (@Tropic.Step.cmp_link qq3 qq11 qq7 _ (Tropic.Step.cost_ub _ _ qq20) qq14) (@Tropic.Mag.rootMark qq3 _)) :);
                     have qq25 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq3 _ 0 _ 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq16 _ qq24) (@Tropic.checked qq3 _ _ 7 rfl rfl) :);
                     have qq27 := (Tropic.Mag.weak _ _ _ _ _ _ qq26 _ _ qq8 k qq5 qq25 :); have qq29 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq8 _ _ qq26 qq1 qq6 _ qq27 qq28 :); (Tropic.Mag.finish _ _ qq29 :)
                   exact Classical.byContradiction qq30),a.mono h,b⟩
  · exact ⟨r,n,m,a,b.mono h⟩

end Cable

theorem Curve.threshold (f : Curve G) {r : ℤˢ} (n : 0 ≤ r) (m : G.Mod r) (t : ℝˢ) :
    ∃ j : ℤˢ, ∀ i : ℤˢ, -r ≤ i → i ≤ r → (t ≤ f i ↔ j ≤ i) := by
  let I := ZSeg (-r) r
  have : G.Small I := ZSeg.small _ _ (by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                     let q5 := Tropic.Step.one q4
                                                     have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                     have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => -hintCast r) (Tropic.fork q4 2 (fun h => hintCast r) fun h =>
                                                       Tropic.Step.zero q4) }) 1 (-hintCast r) 7 rfl rfl
                                                     have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => -hintCast r) (Tropic.fork q4 2 (fun h => hintCast r) fun h =>
                                                       Tropic.Step.zero q4) }) 2 (hintCast r) 7 rfl rfl
                                                     have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => -hintCast r) (Tropic.fork q4 2 (fun h => hintCast r) fun h =>
                                                       Tropic.Step.zero q4) }) 3 (Tropic.Step.zero q4) 7 rfl rfl
                                                     have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.negRow q4 (hintCast r))
                                                     have q13 := Tropic.Lin.ofZero _ _ false (-hintCast r) _ (Tropic.Lin.rzNeg _ _ _ q12)
                                                     have q14 := Tropic.Lin.ofGood _ _ false (-hintCast r) true _ _ q11 rfl
                                                     have q20 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => -hintCast r) (Tropic.fork q4 2 (fun h => hintCast r) fun h =>
                                                       Tropic.Step.zero q4) }) 0 q5 7 rfl rfl
                                                     have q23 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => -hintCast r) (Tropic.fork q4 2 (fun h => hintCast r) fun h =>
                                                       Tropic.Step.zero q4) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 7 1)))))) 7 rfl rfl
                                                     have q25 := fun (q1 : ¬Scale.Mod G (-hintCast r)) => have q16 := (Tropic.Step.cmp_z q4 (Scale.v G) (-hintCast r) q5 q1 :); have q18 := (fun (q8 : ¬Tropic.Cmp q4 (Tropic.Step.two q4)
                                                       (-hintCast r) (hintCast r)) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q14 (Tropic.Pack.spot (Nat.pow 7 2))
                                                       (Tropic.Lin.ofSmall _ _ false _ false _ _ q10 q8) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q13 _ q15) 0
                                                       (@Tropic.checked q4 _ _ 7 rfl rfl) q16 :) :); have q19 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) q16 :);
                                                       have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q20 m q19 (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q22 := (Tropic.Mag.plus _ _ _ _ q21 _ (@Tropic.Mag.weak q4 _ _ _ _ _ q9 _ _ q10
                                                       (Classical.byContradiction q18) q16 (@Tropic.Mag.twoMark q4 _)) :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ q9 q1 q7 _ q22 q23 :); (Tropic.Mag.finish _ _ q24 :)
                                                     exact Classical.byContradiction q25)) m
  have : Nonempty I := ⟨ZSeg.mk r ((neg_nonpos.mpr n).trans n) le_rfl⟩
  let g (i : I) := if t ≤ f (ZSeg.val i) then ZSeg.val i else r+1
  have : ∃ a, ∀ i, g a ≤ g i := by
    obtain ⟨u,e⟩ := (show Legal g by unfold g; exact fun I_1 => plot_fun fun J r_1 x a => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ =>
                                       ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty t) J) (Plot.app (Plot.app (legal_run J) (legal_auto f J)) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ)
                                       (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2))
                                       (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ)
                                       (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty (-r)) r) J) ‹Plot x›))))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ =>
                                       ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ)
                                       (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty (-r)) r) J) ‹Plot x›)) (legal_auto (r + 1) J)).internal
    rw [e]
    have fin : HFinite I := inferInstance
    have ne : Nonempty I := inferInstance
    (suffices q0 : ∀ {r : ℤ}, Finite ↥(Finset.Icc (-r) r) → Nonempty ↥(Finset.Icc (-r) r) → ∀ (u : ↥(Finset.Icc (-r) r) → ℤ), ∃ a, ∀ (i : ↥(Finset.Icc (-r) r)), u a ≤ u i from (by
        set_option backward.isDefEq.respectTransparency false in
        have q73 := fun (q1 : ShelfModel.Stage) => have q71 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 r q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ r _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℤ Int.instNegInt r) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (-r) _ (fun i => -q2 i) (@Transfer.Prog.models_empty q1) q5 :);
          have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ r _ q2 q6 q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ I _ (fun i => ↥(Finset.Icc (-q2 i) (q2 i))) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q9 :); have q69 := (fun (q11 : Reidx q1)
          (q12 : ∀ (i : ShelfModel.Sample), Finite ↥(Finset.Icc (-q2 (q11.run i)) (q2 (q11.run i)))) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ r _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage)
          (Rep.reidx q3 q11) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℤ Int.instNegInt r) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (-r) _ (fun i => -q2 (q11.run i))
          (@Transfer.Prog.models_empty q11.stage) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ r _ (fun i => q2 (q11.run i)) q15 (Rep.reidx q3 q11) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ↥(Finset.Icc ρ.1.2 ρ.2)) _ _ q16 :); have q67 := (fun (q18 : Reidx q11.stage) (q19 : ∀ (i : ShelfModel.Sample), Nonempty ↥(Finset.Icc (-q2 (q11.run (q18.run i))) (q2 (q11.run (q18.run i))))) =>
          have q20 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (-r) _ (fun i => -q2 (q11.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instNegHy._proof_1 ℤ Int.instNegInt r) _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ r _ _ (@Transfer.Prog.models_empty q18.stage) (@Rep.reidx _ _ _ r _ (Rep.reidx q3 q11) q18))) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ r _ (fun i => q2
          (q11.run (q18.run i))) q20 (Rep.reidx (Rep.reidx q3 q11) q18) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ I _ (fun i => ↥(Finset.Icc (-q2 (q11.run (q18.run i))) (q2 (q11.run (q18.run i))))) (@Transfer.Prog.models_empty q18.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q23 (@Transfer.tr_std q18.stage Type ℤ) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q65 := (fun (q26 : Reidx q18.stage)
          (q27 : (i : ShelfModel.Sample) → ↥(Finset.Icc (-q2 (q11.run (q18.run (q26.run i)))) (q2 (q11.run (q18.run (q26.run i))))) → ℤ) (q28 : Rep q26.stage u q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (-r) _
          (fun i => -q2 (q11.run (q18.run (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instNegHy._proof_1 ℤ Int.instNegInt r) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ r _ _
          (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ _ _ r _ (Rep.reidx (Rep.reidx q3 q11) q18) q26))) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ r _ (fun i => q2 (q11.run (q18.run (q26.run i)))) q29
          (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q18) q26) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) _ _ q30 :); have q59 := (fun (q32 : NSA.Obj.El I) (q33 : Reidx q26.stage)
          (q34 : (i : ShelfModel.Sample) → ↥(Finset.Icc (-q2 (q11.run (q18.run (q26.run (q33.run i))))) (q2 (q11.run (q18.run (q26.run (q33.run i))))))) (q35 : Rep q33.stage q32 q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
          (fixed ℤ) _ (-r) _ (fun i => -q2 (q11.run (q18.run (q26.run (q33.run i))))) (@Transfer.Prog.models_empty q33.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instNegHy._proof_1 ℤ Int.instNegInt r) _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ r _ _ (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ r _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q18) q26) q33))) :); have q37 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q18) q26) q33 :);
          have q38 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ r _ (fun i => q2 (q11.run (q18.run (q26.run (q33.run i))))) q36 q37 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) _ _ q38 :);
          have q57 := (fun (q40 : NSA.Obj.El I) (q41 : Reidx q33.stage) (q42 : (i : ShelfModel.Sample) → ↥(Finset.Icc (-q2 (q11.run (q18.run (q26.run (q33.run (q41.run i)))))) (q2 (q11.run (q18.run (q26.run (q33.run (q41.run i))))))))
          (q43 : Rep q41.stage q40 q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (-r) _ (fun i => -q2 (q11.run (q18.run (q26.run (q33.run (q41.run i)))))) (@Transfer.Prog.models_empty q41.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instNegHy._proof_1 ℤ Int.instNegInt r) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ r _ _ (@Transfer.Prog.models_empty q41.stage) (@Rep.reidx _ _ _ r _ q37 q41))) :);
          have q45 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ r _ (fun i => q2 (q11.run (q18.run (q26.run (q33.run (q41.run i)))))) q44 (@Rep.reidx _ _ _ r _ q37 q41) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ↥(Finset.Icc ρ.1.2 ρ.2)) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => ↥(Finset.Icc (-q2 (q11.run (q18.run (q26.run (q33.run (q41.run i)))))) (q2 (q11.run (q18.run
          (q26.run (q33.run (q41.run i)))))))) (@Transfer.Prog.models_empty q41.stage) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q47
          (@Transfer.tr_std q41.stage Type ℤ) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℤ)) _ u _ (fun i => q27 (q33.run (q41.run i))) q48 (@Rep.reidx _ _ _ u _
          (@Rep.reidx _ _ _ u q27 q28 q33) q41) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q32 _ (fun i => q34 (q41.run i)) q49 (@Rep.reidx _ I _ q32 q34 q35 q41) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 I (fixed ℤ) u q32) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (ieval u q32) _ (fun i => q27 (q33.run (q41.run i)) (q34 (q41.run i))) (@Transfer.Prog.models_empty q41.stage) q51 :);
          have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q40 _ q42 q49 q43 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℤ) u q40) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
          ℤ) (fixed ℤ) _ (ieval u q40) _ (fun i => q27 (q33.run (q41.run i)) (q42 i)) q52 q54 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q55 :) :); (@Transfer.tr_all q33.stage I (fun i => ↥(Finset.Icc (-q2 (q11.run (q18.run
          (q26.run (q33.run i))))) (q2 (q11.run (q18.run (q26.run (q33.run i))))))) (fun i => ieval u q32 ≤ ieval u i) (fun i i_1 => q27 (q33.run i) (q34 i) ≤ q27 (q33.run i) i_1) q39 q57 :) :); have q60 := (Transfer.tr_ex I _ (fun a =>
          ∀ (i : NSA.Obj.El I), ieval u a ≤ ieval u i) (fun i a => ∀ (i_1 : ↥(Finset.Icc (-q2 (q11.run (q18.run (q26.run i)))) (q2 (q11.run (q18.run (q26.run i)))))), q27 i a ≤ q27 i i_1) q31 q59 :); have q63 := (fun
          (q61 : ShelfModel.Sample) => q0 (q12 (q18.run (q26.run q61))) (q19 (q26.run q61)) (q27 q61) :); (Transfer.doneBase q26.stage _ (Transfer.finish _ _ q60 q63) :) :); (Transfer.discharge _ _ (Arr I (fixed ℤ)) _ _ q25 q65 :) :);
          (Transfer.dischargeProof _ _ _ ne _ (Transfer.tr_nonempty I _ q17) q67 :) :); (Transfer.dischargeProof _ _ _ fin _ (Transfer.tr_fact (IsHFinite I) _ q10) q69 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q71 :)
        exact Transfer.doneClose _ _ q73); rename_i qc0; clear r n m I qc0 this g u e fin ne; intro r fin ne u)
    exact Finite.exists_min _
  obtain ⟨a,h⟩ := this
  refine ⟨g a,fun i l u => ⟨fun k => ?_, fun k => ?_⟩⟩
  · refine (h (ZSeg.mk i l u)).trans ?_
    unfold g; simp [k]
  · unfold g at k; split at k
    · exact le_trans (by assumption) (f.mono (show (ZSeg.val a : ℝˢ) ≤ i by exact_mod_cast k))
    · (set_option backward.isDefEq.respectTransparency false in
       let q2 : (Hy ℝ) := hintCast i
       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
       have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q7 := Tropic.Step.one q5
       have q9 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
       have q10 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q9 rfl
       let q11 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
       have q12 := Tropic.X.NF.scale q5 q7 2 q11 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) 0 2 1 0 rfl (Tropic.Op.castRow q5 2) (Tropic.X.NF.one q5) q10
       have q15 := fun (q3 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) 2 q7) => have q8 := (Tropic.X.D.small _ false _ false q7 _ (Tropic.X.NF.one q5) q3 :); have q13 := (Tropic.X.D.donePos _ _ _ _
         (Tropic.X.D.scale _ _ _ _ _ _ _ _ q8 q10) q12 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q13) :)
       have q18 := fun (q16 : Tropic.Good q5 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q16)
       have q21 := fun (q19 : ¬Tropic.Good q5 true false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.sign_cover _ _ q19)
       have q22 := Tropic.X.D.good _ _ q7 _ _ _ q12 (Classical.byContradiction q21)
       have q23 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
       have q24 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q22 q23) (Tropic.X.NF.one q5)
       let q25 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hintCast r) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
       have q26 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q27 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
       have q28 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q27)
       have q29 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q26 q28
       have q30 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q2 (hintCast r)) (Tropic.X.NF.atom q5 q2) (Tropic.X.NF.atom q5 (hintCast r)) q29
       have q31 := Tropic.X.Map.weak q5 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal i r
       have q32 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (hintCast r))) q31 u
       have q33 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q34 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
       have q35 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q26 q33 q34
       have q36 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q7 _ _ _ q30 q32) q35
       let q37 : (Hy ℝ) := hintCast (r + 1)
       let q38 : (Hy ℝ) := hintCast r + hintCast 1
       have q39 := Tropic.Op.aliasEq q5 q37 q38 (Cash.NSARules.int_add r 1)
       have q40 := Tropic.Op.aliasEq q5 (hintCast 1) q7 Cash.NSARules.int_one
       have q41 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
       have q42 := Tropic.X.NF.scale q5 q7 (hintCast 1) q11 q11 0 1 0 0 rfl q40 (Tropic.X.NF.one q5) q41
       let q43 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q25
       have q44 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) q43 q11
       let q45 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q11 q43
       have q46 := Tropic.X.NF.add q5 (hintCast r) (hintCast 1) q38 q43 q11 q45 rfl (Tropic.X.NF.atom q5 (hintCast r)) q42 q44
       have q47 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q25
       have q48 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
       have q49 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q11 q43
       have q50 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q41 q48 q49
       have q51 := Tropic.X.NF.scale q5 q38 q37 q45 q45 0 1 0 0 (@Eq.refl Bool true) q39 q46 q50
       have q52 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q53 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q45
       have q54 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q52 q53
       have q55 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q37 q2) q51 (Tropic.X.NF.atom q5 q2) q54
       have q56 := Tropic.X.Map.weak q5 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal (r + 1) i
       have q57 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q37 q2)) q56 k
       have q58 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q59 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q60 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q58 q59 q34
       have q61 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q60 q52 q34
       have q62 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q7 _ _ _ q55 q57) q61
       have q63 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
       have q64 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q59 q63
       have q65 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q64 q52 q63
       have q66 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q67 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q36 q62 q65) (Tropic.X.NF.one q5) q66
       have q68 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15) q18 (Tropic.Step.sign_zero _ _ q24 q67)
       exact Classical.byContradiction (fun (q1 : ¬t ≤ f.run q2) => q68))

theorem Ray.bend_cut {f : Curve G} {r : ℤˢ} {X : E.Ray} (x : X.ZBox r) {t : ℝˢ} {j : ℤˢ}
    (e : ∀ i : ℤˢ, -r ≤ i → i ≤ r → (t ≤ f i ↔ j ≤ i)) :
    (X.bend f).cut t = X.cut j := by
  ext1; funext w; dsimp only [_root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bit_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.cut_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.scale_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.zero_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.const_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.top_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bot_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.add_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.bend_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.shift_val]
  (suffices q0 : ∀ (x13 : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x13) → (Scale.Mod G y) → (@And (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x13)) x13) (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (-r)) x13)
     (x13 ≤ hintCast r))) → @Iff (t ≤ f.run x13) (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast j) x13) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (X.val w) (stageOf (X.val w) (X.val w))
      have q2 := Stage.Mark.eq_iff (@Stage.Eval.cut G κ C _ _ _ _ _ _ (@Stage.Eval.rescore G κ C _ _ _ _ _ _ (@Stage.Eval.x G κ C _ _ _ _) _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f)) t) (Stage.Eval.cut q1 (hintCast j))
      have q3 := Stage.usingHyp _ (Stage.Two.goal q2) (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ q1 _ r)) (x w)
      exact Stage.finish _ q3 q0))
  rintro z _ _ _ ⟨h,a,b⟩
  rw [← h,e, hintCast_le]
  · rw [← h] at a; exact_mod_cast a
  · rw [← h] at b; exact_mod_cast b

theorem Ray.bend_cuts {X : E.Ray} (x : X.Whole p) (f : Curve G) (t : ℝˢ) :
    ∃ j : ℤˢ, (X.bend f).cut t = X.cut j := by
  obtain ⟨r,n,m,z⟩ := x
  obtain ⟨j,e⟩ := f.threshold n (by (set_option backward.isDefEq.respectTransparency false in
                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                     let q4 := Tropic.Step.one q3
                                     let q7 := Tropic.Step.cost q3 (Scale.R.val p)
                                     have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => hintCast r) }) 1 q4 7 rfl rfl
                                     have q9 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q8)
                                     let q11 := Tropic.Step.two q3
                                     have q14 := fun (q12 : Tropic.Good q3 false false q7) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q12)
                                     have q16 := Tropic.Mag.ofUnit q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => hintCast r) }) (Scale.v G)
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q9
                                     have q21 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => hintCast r) }) 0 q7 7 rfl rfl
                                     have q22 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => hintCast r) }) 2
                                       (Scale.R.val p) 7 rfl rfl
                                     have q26 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => hintCast r) }) 3
                                       (hintCast r) 7 rfl rfl
                                     have q27 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => hintCast r) }) (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 7 3))))) 7 rfl rfl
                                     have q29 := fun (q1 : ¬Scale.Mod G (hintCast r)) => have q5 := (Tropic.Step.cmp_z q3 (Scale.v G) (hintCast r) q4 q1 :); have q6 := (Tropic.Step.cmp_link q3 (Scale.R.val p) (hintCast r) q4 m q5 :);
                                       have q20 := (fun (q10 : Tropic.Cmp q3 q11 q7 q4) => have q15 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q7 7 rfl rfl) _ _ q8 q10 q14 (Tropic.Mag.twoMark q3 (Scale.v G)) :);
                                       have q17 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q7 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q16 _ q15) (@Tropic.checked q3 _ _ 7 rfl rfl) :);
                                       have q18 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) _ _ q8 m q5 q17 :); have q19 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _
                                       (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) q1 q6 _ q18 (@Tropic.checked q3 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q19 :) :); have q23 := (Tropic.Mag.weak _ _ _ q11 _ _ q21 _ _ q22
                                       (Tropic.Step.cost_ub _ _ q20) q14 (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q3 _ _ _ _ _ q22 q4 _ q8 (@Scale.R.mod G p)
                                       (@Tropic.Step.cmp_link q3 q11 q7 _ (Tropic.Step.cost_ub _ _ q20) q14) (@Tropic.Mag.rootMark q3 _)) :); have q25 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 _ 7 rfl rfl) _
                                       (Tropic.Mag.plus _ _ _ _ q16 _ q24) (@Tropic.checked q3 _ _ 7 rfl rfl) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q26 q1 q6 _ (Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ q8 m q5 q25) q27 :);
                                       (Tropic.Mag.finish _ _ q28 :)
                                     exact Classical.byContradiction q29)) t
  exact ⟨j,bend_cut z e⟩

namespace Cable

variable {L : ℝˢ} {F : Bay E p} {P : Cable E p D q L}
variable {X X' Y Y' Z Z' : E.Ray} {U U' V V' W W' : D.Ray}

variable {f : Curve G} {g : Curve H}

theorem Wire.link_bend (x : P.Wire X U) (eq : f.run = g.run) (t : ℝˢ) :
    P.link ((X.bend f).cut t) ((U.bend g).cut t) := by
  obtain ⟨r,n,m,a,b⟩ := x.box
  obtain ⟨j,e⟩ := f.threshold n (by (set_option backward.isDefEq.respectTransparency false in
                                     have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let qq3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq2 }
                                     let qq4 := Tropic.Step.one qq3
                                     let qq7 := Tropic.Step.cost qq3 (Scale.R.val p)
                                     have qq8 := Tropic.spot_intro qq3 ({ base := 7, env := Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => qq7) fun h => qq4) (Tropic.fork qq3 2 (fun h => Scale.R.val p) fun h =>
                                       hintCast r) }) 1 qq4 7 rfl rfl
                                     have qq9 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ qq8)
                                     let qq11 := Tropic.Step.two qq3
                                     have qq14 := fun (qq12 : Tropic.Good qq3 false false qq7) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq12)
                                     have qq16 := Tropic.Mag.ofUnit qq3 ({ base := 7, env := Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => qq7) fun h => qq4) (Tropic.fork qq3 2 (fun h => Scale.R.val p) fun h => hintCast r) }) (Scale.v G)
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) qq9
                                     have qq21 := Tropic.spot_intro qq3 ({ base := 7, env := Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => qq7) fun h => qq4) (Tropic.fork qq3 2 (fun h => Scale.R.val p) fun h =>
                                       hintCast r) }) 0 qq7 7 rfl rfl
                                     have qq22 := Tropic.spot_intro qq3 ({ base := 7, env := Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => qq7) fun h => qq4) (Tropic.fork qq3 2 (fun h => Scale.R.val p) fun h => hintCast r) }) 2
                                       (Scale.R.val p) 7 rfl rfl
                                     have qq26 := Tropic.spot_intro qq3 ({ base := 7, env := Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => qq7) fun h => qq4) (Tropic.fork qq3 2 (fun h => Scale.R.val p) fun h => hintCast r) }) 3
                                       (hintCast r) 7 rfl rfl
                                     have qq28 := Tropic.checked qq3 ({ base := 7, env := Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => qq7) fun h => qq4) (Tropic.fork qq3 2 (fun h => Scale.R.val p) fun h => hintCast r) })
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                                     have qq30 := fun (qq1 : ¬Scale.Mod G (hintCast r)) => have qq5 := (Tropic.Step.cmp_z qq3 (Scale.v G) (hintCast r) qq4 qq1 :); have qq6 := (Tropic.Step.cmp_link qq3 (Scale.R.val p)
                                       (hintCast r) qq4 m qq5 :); have qq20 := (fun (qq10 : Tropic.Cmp qq3 qq11 qq7 qq4) => have qq15 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq3 _ 0 qq7 7 rfl rfl) _ _ qq8 qq10 qq14
                                       (Tropic.Mag.twoMark qq3 (Scale.v G)) :); have qq17 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq3 _ 0 qq7 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq16 _ qq15)
                                       (@Tropic.checked qq3 _ _ 7 rfl rfl) :); have qq18 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq3 _ 3 _ 7 rfl rfl) _ _ qq8 m qq5 qq17 :); have qq19 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq8 _ _
                                       (@Tropic.spot_intro qq3 _ 3 _ 7 rfl rfl) qq1 qq6 _ qq18 (@Tropic.checked qq3 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ qq19 :) :); have qq23 := (Tropic.Mag.weak _ _ _ qq11 _ _ qq21 _ _ qq22
                                       (Tropic.Step.cost_ub _ _ qq20) qq14 (Tropic.Mag.twoMark qq3 (Scale.v G)) :); have qq24 := (Tropic.Mag.plus _ _ _ _ qq23 _ (@Tropic.Mag.weak qq3 _ _ _ _ _ qq22 qq4 _ qq8 (@Scale.R.mod G p)
                                       (@Tropic.Step.cmp_link qq3 qq11 qq7 _ (Tropic.Step.cost_ub _ _ qq20) qq14) (@Tropic.Mag.rootMark qq3 _)) :); have qq25 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq3 _ 0 _ 7 rfl rfl) _
                                       (Tropic.Mag.plus _ _ _ _ qq16 _ qq24) (@Tropic.checked qq3 _ _ 7 rfl rfl) :); have qq27 := (Tropic.Mag.weak _ _ _ _ _ _ qq26 _ _ qq8 m qq5 qq25 :);
                                       have qq29 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq8 _ _ qq26 qq1 qq6 _ qq27 qq28 :); (Tropic.Mag.finish _ _ qq29 :)
                                     exact Classical.byContradiction qq30)) t
  rw [Ray.bend_cut a e]
  rw [eq] at e
  rw [Ray.bend_cut b e]
  exact x.cut _

theorem match_tame (P : Cable E p D q L) (eq : f.run = g.run) (t : f.Tame p) : g.Tame q := by
  (set_option backward.isDefEq.respectTransparency false in
   have qq6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq6 }
   let qq8 := Tropic.Step.one qq7
   let qq11 := Tropic.Step.cost qq7 (Scale.R.val q)
   let qq15 := Tropic.Step.two qq7
   have qq18 := fun (qq16 : Tropic.Good qq7 false false qq11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq16)
   let qq37 := Tropic.Step.cost qq7 (Scale.R.val p)
   have qq43 := fun (qq41 : Tropic.Good qq7 false false qq37) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq41)
   exact fun ⦃qq1 : NSA.Obj.El (fixed ℝ)⦄ (qq2 : Grow (Scale.R.val q) qq1 1) => have qq3 := (@congrArg _ Prop _ _ (fun _a => Grow (Scale.R.val q) (_a qq1) 1) (Eq.symm eq) :); have qq12 := (Tropic.spot_intro qq7
     ({ base := 7, env := Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq11) fun h => qq8) (Tropic.fork qq7 2 (fun h => Scale.R.val q) fun h => qq1) }) 1 qq8 7 rfl rfl :); have qq13 := (Tropic.Mag.negUnit _ _ _
     (Tropic.Mag.ofOne _ _ _ qq12) :); have qq20 := (Tropic.Mag.ofUnit qq7 ({ base := 7, env := Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq11) fun h => qq8) (Tropic.fork qq7 2 (fun h => Scale.R.val q) fun h => qq1) }) (Scale.R.val p)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) qq13 :); have qq25 := (Tropic.spot_intro qq7 ({ base := 7, env := Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq11) fun h => qq8) (Tropic.fork qq7 2 (fun h => Scale.R.val q)
     fun h => qq1) }) 0 qq11 7 rfl rfl :); have qq26 := (Tropic.spot_intro qq7 ({ base := 7, env := Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq11) fun h => qq8) (Tropic.fork qq7 2 (fun h => Scale.R.val q) fun h => qq1) }) 2
     (Scale.R.val q) 7 rfl rfl :); have qq30 := (Tropic.spot_intro qq7 ({ base := 7, env := Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq11) fun h => qq8) (Tropic.fork qq7 2 (fun h => Scale.R.val q) fun h => qq1) }) 3 qq1 7 rfl rfl :);
     have qq32 := (Tropic.checked qq7 ({ base := 7, env := Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq11) fun h => qq8) (Tropic.fork qq7 2 (fun h => Scale.R.val q) fun h => qq1) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl :); have qq34 := (fun (qq5 : ¬Grow
     (Scale.R.val p) qq1 1) => have qq9 := (Tropic.Step.cmp_z qq7 (Scale.R.val p) qq1 qq8 qq5 :); have qq10 := (Tropic.Step.cmp_link qq7 (Scale.R.val q) qq1 qq8 qq2 qq9 :); have qq24 := (fun (qq14 : Tropic.Cmp qq7 qq15 qq11 qq8) =>
     have qq19 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq7 _ 0 qq11 7 rfl rfl) _ _ qq12 qq14 qq18 (Tropic.Mag.twoMark qq7 (Scale.R.val p)) :); have qq21 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro qq7 _ 0 qq11 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq20 _ qq19) (@Tropic.checked qq7 _ _ 7 rfl rfl) :); have qq22 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq7 _ 3 qq1 7 rfl rfl) _ _ qq12 qq2 qq9 qq21 :);
     have qq23 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq12 _ _ (@Tropic.spot_intro qq7 _ 3 qq1 7 rfl rfl) qq5 qq10 _ qq22 (@Tropic.checked qq7 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ qq23 :) :);
     have qq27 := (Tropic.Mag.weak _ _ _ qq15 _ _ qq25 _ _ qq26 (Tropic.Step.cost_ub _ _ qq24) qq18 (Tropic.Mag.twoMark qq7 (Scale.R.val p)) :); have qq28 := (Tropic.Mag.plus _ _ _ _ qq27 _ (@Tropic.Mag.weak qq7 _ _ _ _ _ qq26 qq8 _ qq12
     (@And.right _ _ (@aligned G κ C H κ' C' E p D q L P)) (@Tropic.Step.cmp_link qq7 qq15 qq11 _ (Tropic.Step.cost_ub _ _ qq24) qq18) (@Tropic.Mag.rootMark qq7 _)) :); have qq29 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro qq7 _ 0 _ 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq20 _ qq28) (@Tropic.checked qq7 _ _ 7 rfl rfl) :); have qq31 := (Tropic.Mag.weak _ _ _ _ _ _ qq30 _ _ qq12 qq2 qq9 qq29 :);
     have qq33 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq12 _ _ qq30 qq5 qq10 _ qq31 qq32 :); (Tropic.Mag.finish _ _ qq33 :) :); have qq38 := (Tropic.spot_intro qq7
     ({ base := 7, env := Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq37) fun h => qq8) (Tropic.fork qq7 2 (fun h => Scale.R.val p) fun h => f.run qq1) }) 1 qq8 7 rfl rfl :); have qq39 := (Tropic.Mag.negUnit _ _ _
     (Tropic.Mag.ofOne _ _ _ qq38) :); have qq45 := (Tropic.Mag.ofUnit qq7 ({ base := 7, env := Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq37) fun h => qq8) (Tropic.fork qq7 2 (fun h => Scale.R.val p) fun h => f.run qq1) })
     (Scale.R.val q) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) qq39 :); have qq54 := (Tropic.spot_intro qq7 ({ base := 7, env := Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq37) fun h => qq8) (Tropic.fork qq7 2 (fun h =>
     Scale.R.val p) fun h => f.run qq1) }) 3 (f.run qq1) 7 rfl rfl :); have qq56 := (Tropic.checked qq7 ({ base := 7, env := Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq37) fun h => qq8) (Tropic.fork qq7 2 (fun h => Scale.R.val p)
     fun h => f.run qq1) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 7 3))))) 7 rfl rfl :); have qq58 := (fun (qq4 : ¬Grow (Scale.R.val q) (f.run qq1) 1) => have qq35 := (Tropic.Step.cmp_z qq7 (Scale.R.val q) (f.run qq1) qq8 qq4 :); have qq36 := (Tropic.Step.cmp_link qq7 (Scale.R.val p)
     (f.run qq1) qq8 (@t _ (Classical.byContradiction qq34)) qq35 :); have qq49 := (fun (qq40 : Tropic.Cmp qq7 qq15 qq37 qq8) => have qq44 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq7 _ 0 qq37 7 rfl rfl) _ _ qq38 qq40 qq43
     (Tropic.Mag.twoMark qq7 (Scale.R.val q)) :); have qq46 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq7 _ 0 qq37 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq45 _ qq44) (@Tropic.checked qq7 _ _ 7 rfl rfl) :);
     have qq47 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq7 _ 3 _ 7 rfl rfl) _ _ qq38 (@t _ (Classical.byContradiction qq34)) qq35 qq46 :); have qq48 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq38 _ _
     (@Tropic.spot_intro qq7 _ 3 _ 7 rfl rfl) qq4 qq36 _ qq47 (@Tropic.checked qq7 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ qq48 :) :); have qq50 := (Tropic.Step.cmp_link _ qq15 _ _ (Tropic.Step.cost_ub _ _ qq49) qq43 :);
     have qq51 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq7 _ 2 _ 7 rfl rfl) _ _ qq38 (And.left (@aligned G κ C H κ' C' E p D q L P)) qq50 (Tropic.Mag.rootMark qq7 (Scale.R.val q)) :); have qq52 := (Tropic.Mag.plus _ _ _ _ qq51 _
     (@Tropic.Mag.weak qq7 _ _ qq15 qq37 _ (@Tropic.spot_intro qq7 _ 0 qq37 7 rfl rfl) _ _ (@Tropic.spot_intro qq7 _ 2 _ 7 rfl rfl) (Tropic.Step.cost_ub _ _ qq49) qq43 (Tropic.Mag.twoMark qq7 (Scale.R.val q))) :);
     have qq53 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq7 _ 0 _ 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq45 _ qq52) (@Tropic.checked qq7 _ _ 7 rfl rfl) :); have qq55 := (Tropic.Mag.weak _ _ _ _ _ _ qq54 _ _ qq38 (@t _
     (Classical.byContradiction qq34)) qq35 qq53 :); have qq57 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq38 _ _ qq54 qq4 qq36 _ qq55 qq56 :); (Tropic.Mag.finish _ _ qq57 :) :); (Eq.mpr (id qq3) (Classical.byContradiction qq58) :))

/-- Can transport common bends because the cuts simply reindex. -/
theorem Wire.bend (x : P.Wire X U) (eq : f.run = g.run) (t : f.Tame p) (w : f.Whole) :
    P.Wire (X.bend f) (U.bend g) :=
  ⟨x.src.bend t w,x.dst.bend (P.match_tame eq t) (by intro; rw [← eq]; exact w _),
    fun _ => x.link_bend eq _⟩

theorem Twin.bend (x : P.Twin F X X' U U') (eq : f.run = g.run) (t : f.Tame p) (w : f.Whole) :
    P.Twin F (X.bend f) (X'.bend f.flip) (U.bend g) (U'.bend g.flip) :=
  ⟨x.wave.bend t w,x.fst.bend eq t w,x.snd.bend (by funext; simp only [Curve.flip_run,eq]) t.flip w.flip⟩

end Cable
end OAI.NumberTheory.RankCircuits.XTR.Lab
