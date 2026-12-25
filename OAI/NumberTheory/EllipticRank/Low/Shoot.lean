-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Spool
public import OAI.NumberTheory.RankCircuits.HX.DimPi

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable

variable {r : Reel}

def Quick (q : Compiler r.C) (D : ℝˢ) {a} (U : r.C.Zone a) : Prop :=
  q.Fast (fun _ => D) (fun _ : Probe.solo => U)

theorem Quick.fast {q : Compiler r.C} {D} {a} {U : r.C.Zone a} (h : Quick q D U)
    {I : NSA.Obj.{3}} : q.Fast (fun _ => D) (fun _ : I => U) :=
  Compiler.Fast.pull (hg := by (set_option backward.isDefEq.respectTransparency false in
                     have qq32 := fun (qq1 : ShelfModel.Stage) => have qq30 := (fun (qq2 : ShelfModel.Sample → Type 3) (qq3 : Rep qq1 I qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                       (Type 3)) _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ Probe.solo.obj _ (fun i => PUnit.{4}) qq4 (@Transfer.tr_std qq1
                       (Type 3) (PUnit.{4})) :); have qq6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq5 :); have qq24 := (fun (qq7 : NSA.Obj.El (Arr I Probe.solo.obj)) (qq8 : Reidx qq1) (qq9 : (i : ShelfModel.Sample) → qq2
                       (qq8.run i) → PUnit.{4}) (qq10 : Rep qq8.stage qq7 qq9) => have qq22 := (fun (qq11 : NSA.Obj.El I) (qq12 : Reidx qq8.stage) (qq13 : (i : ShelfModel.Sample) → qq2 (qq8.run (qq12.run i)))
                       (qq14 : Rep qq12.stage qq11 qq13) => have qq15 := (@Transfer.tr_std qq12.stage (PUnit.{4}) PUnit.unit :); have qq16 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => qq2
                       (qq8.run (qq12.run i))) (@Transfer.Prog.models_empty qq12.stage) (Rep.reidx (Rep.reidx qq3 qq8) qq12) :); have qq17 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ Probe.solo.obj _
                       (fun i => PUnit.{4}) qq16 (@Transfer.tr_std qq12.stage (Type 3) (PUnit.{4})) :); have qq18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I Probe.solo.obj) _ qq7 _ (fun i => qq9 (qq12.run i)) qq17
                       (Rep.reidx qq10 qq12) :); have qq19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq11 _ qq13 qq18 qq14 :); have qq20 := (Transfer.Prog.rep_read _ _ _ _ _
                       (@ieval._proof_1 I Probe.solo.obj qq7 qq11) _ qq19 :); (Transfer.tr_eq _ _ _ (ieval qq7 qq11) _ _ qq15 qq20 :) :); (Transfer.tr_all _ _ (fun i => std PUnit.unit = ieval qq7 i) (fun i i_1 => PUnit.unit = qq9 i i_1)
                       (Rep.reidx qq3 qq8) qq22 :) :); have qq25 := (@Transfer.tr_ex qq1 (Arr I Probe.solo.obj) (fun i => qq2 i → PUnit.{4}) (fun g => ∀ (i : NSA.Obj.El I), std PUnit.unit = ieval g i) (fun i g =>
                       ∀ (i : qq2 i), PUnit.unit = g i) qq6 qq24 :); have qq28 := (fun (qq26 : ShelfModel.Sample) => @AutoInt.solve (qq2 qq26) (PUnit.{4}) (fun i => PUnit.unit) :); (Transfer.doneBase qq1 _
                       (Transfer.finish _ _ qq25 qq28) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq30 :)
                     exact AutoInt.of_spec (Transfer.doneClose _ _ qq32))) h (fun _ => std PUnit.unit)

structure Shoot (q : Cold r.C) where
  low : Oracle.Low r.L
  thin : Oracle.Thin r.G.v
  n : ℕˢ
  npos : 0 < n
  long : 1 ≺ₐ[r.L.v] (n : ℝˢ)
  mod : r.G.Mod n
  short : (n : ℝˢ) ≼ q.A
  start : ℝˢ
  nonneg : 0 ≤ start
  start_ok : start ≼ q.A
  num : Quick q.toCompiler start r.tape.num
  den : Quick q.toCompiler start r.tape.den

  unit : r.G.R
  pos : 0 < unit
  width : r.L.Mod (r.tape.dim / unit).val

abbrev edgeWall (J : NSA.Obj.{0}) (U : r.C.Zone r.tape.wire)
    (e : U = r.tape.num ∨ U = r.tape.den) : Wall r r.C J where
  get a _ := edge a U
  legal_get := by exact fun I => plot_fun fun J_1 r_1 x a => plot_fun fun J_2 r_2 x_1 a => Plot.app (Plot.app (legal_edge J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (plot_id J_2)))) (legal_auto U J_2)
  image f _ := Zone.image_le_iff.mpr (baseTakes f U e)
  prod a b _ := prod_edge a b U
  pi _ hA := pi_edge _ hA U

abbrev bay (a : r.sig.Wire) : r.C.Obj :=
  ⟨core a,edge a r.tape.num,edge a r.tape.den,edge_mono a r.tape.le⟩

theorem legal_bay : Legal (@bay r) := by unfold bay; exact fun (I : Probe) => plot_fun fun (J : Probe) (r_1 : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → (Reel.sig r).Wire) (a : Plot x) => Plot.app (Plot.app (Plot.app (Plot.app
                                           (Obj.legal_mk J) (Plot.app (legal_core J) ‹Plot x›)) (Plot.app (Plot.app (legal_edge J) ‹Plot x›) (legal_auto r.tape.num J))) (Plot.app (Plot.app (legal_edge J) ‹Plot x›)
                                           (legal_auto r.tape.den J))) (plot_proof fun (i : NSA.Obj.El ↑J) => (fun {r : Reel} (a : (Reel.sig r).Wire) => edge_mono a r.tape.le) (x i))

namespace Shoot

variable {q : Cold r.C} (s : Shoot q)

abbrev J := HFin s.n

instance small : r.G.Small s.J := Scale.small_hFin s.mod

instance : Nonempty s.J := by
  unfold J
  generalize hu : s.n = n
  have h : 0 < n := hu ▸ s.npos
  (suffices qqq0 : ∀ (x7 : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x7) → Nonempty (Fin x7) from (by
      set_option backward.isDefEq.respectTransparency false in
      have qq17 := fun (qq1 : ShelfModel.Stage) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 ℕ 0) :); have qq15 := (fun
        (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 n qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ qq2 qq4 qq3 :); have qq6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq5 :);
        have qq14 := (fun (qq7 : Reidx qq1) (qq8 : ∀ (i : ShelfModel.Sample), 0 < qq2 (qq7.run i)) => have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => qq2 (qq7.run i)) (@Transfer.Prog.models_empty qq7.stage)
        (Rep.reidx qq3 qq7) :); have qq10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq9 :); have qq12 := (fun (qq11 : ShelfModel.Sample) => qqq0 _ (qq8 qq11) :); have qq13 := (Transfer.finish _ _ (Transfer.tr_nonempty
        (HFin n) _ qq10) qq12 :); (Transfer.doneBase qq7.stage _ qq13 :) :); (Transfer.dischargeProof _ _ _ h _ qq6 qq14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq15 :)
      exact Transfer.doneClose _ _ qq17); clear n hu h; intro n h)
  exact ⟨⟨0,h⟩⟩

def count : r.G.R := r.G.res s.n

theorem count_pos : 0 < s.count := by
  simpa [count,J] using (Scale.small_card_pos r.G s.J)

abbrev hall : Hall r where
  B := r.C
  J := s.J
  n := edgeWall _ _ (.inl rfl)
  d := edgeWall _ _ (.inr rfl)
  le a _ := (bay a).le

def meter : Tune r.G r.L where
  le := r.le
  unit := s.count * s.unit
  pos := mul_pos s.count_pos s.pos
  total := s.count * s.unit
  total_pos := mul_pos s.count_pos s.pos
  idx := s.J

abbrev tune : Tune r.G r.L where
  le := r.le
  unit := s.unit
  pos := s.pos
  total := (s.meter.zoom ⊤).unit
  total_pos := (s.meter.zoom ⊤).pos
  idx := s.J

theorem meter_span (X : r.G.R) (x : r.L.R) :
    s.meter.Span (s.count * X) x ↔ s.tune.Span X x := by
  change ((s.count * X / (s.count * s.unit)).val =ₐ[r.L.v] x.val) ↔ _
  rw [mul_div_mul_left _ _ (ne_of_gt s.count_pos)]
  rfl

theorem bay_size (a : r.sig.Wire) : s.tune.Fits (bay a).dim := by
  let I := Cable.J a
  have fit : s.tune.Fits (r.G.res (hcard I) * r.tape.dim) := by
    unfold Tune.Fits
    rw [mul_div_assoc]
    change r.L.Mod (r.G.res (hcard I) * (r.tape.dim / s.unit)).val
    (set_option backward.isDefEq.respectTransparency false in
     let qq2 : (Hy ℝ) := hnatCast (hcard I)
     let qq3 := Scale.res r.G qq2
     have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
     let qq7 := Tropic.Step.one qq6
     let qq9 := Scale.R.val qq3
     let qq10 := qq9 * Scale.R.val (dim r.tape / s.unit)
     let qq14 := qq2 - qq9
     have qq15 := Tropic.spot_intro qq6 ({ base := 13, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq14) (Tropic.fork qq6 1 (fun h => qq7) fun h => qq9)) (Tropic.fork qq6 3 (fun h => Scale.R.val (dim r.tape) / Scale.R.val s.unit)
       (Tropic.fork qq6 4 (fun h => qq10) fun h => qq2)) }) 1 qq7 13 rfl rfl
     have qq16 := Tropic.spot_intro qq6 ({ base := 13, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq14) (Tropic.fork qq6 1 (fun h => qq7) fun h => qq9)) (Tropic.fork qq6 3 (fun h => Scale.R.val (dim r.tape) / Scale.R.val s.unit)
       (Tropic.fork qq6 4 (fun h => qq10) fun h => qq2)) }) 5 qq2 13 rfl rfl
     have qq17 := Tropic.Mag.rootMark qq6 (Tropic.Mag.join qq6 (Scale.v r.G) (Scale.v r.L))
     have qq19 := Tropic.checked qq6 ({ base := 13, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq14) (Tropic.fork qq6 1 (fun h => qq7) fun h => qq9)) (Tropic.fork qq6 3 (fun h => Scale.R.val (dim r.tape) / Scale.R.val s.unit)
       (Tropic.fork qq6 4 (fun h => qq10) fun h => qq2)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) 13 rfl rfl
     have qq21 := Tropic.spot_intro qq6 ({ base := 13, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq14) (Tropic.fork qq6 1 (fun h => qq7) fun h => qq9)) (Tropic.fork qq6 3 (fun h => Scale.R.val (dim r.tape) / Scale.R.val s.unit)
       (Tropic.fork qq6 4 (fun h => qq10) fun h => qq2)) }) 4 qq10 13 rfl rfl
     have qq23 := Tropic.checked qq6 ({ base := 13, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq14) (Tropic.fork qq6 1 (fun h => qq7) fun h => qq9)) (Tropic.fork qq6 3 (fun h => Scale.R.val (dim r.tape) / Scale.R.val s.unit)
       (Tropic.fork qq6 4 (fun h => qq10) fun h => qq2)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) 13 rfl rfl
     let qq30 := Tropic.Step.two qq6
     have qq31 := Tropic.Lin.ofZero _ _ false qq9 _ (@Tropic.Lin.rzNeg qq6 _ _ (@Tropic.Lin.radd qq6 _ qq14 _ (@Tropic.spot_intro qq6 _ 0 qq14 13 rfl rfl) qq9 _ (@Tropic.spot_intro qq6 _ 2 qq9 13 rfl rfl) qq2 _ qq16
       (@Tropic.Op.subRow qq6 qq2 qq9)))
     have qq33 := Tropic.Mag.ofUnit _ _ (Scale.v r.L) _ (@Tropic.Mag.negUnit qq6 _ _ (@Tropic.Mag.ofOne qq6 _ _ qq15))
     have qq46 := Tropic.spot_intro qq6 ({ base := 13, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq14) (Tropic.fork qq6 1 (fun h => qq7) fun h => qq9)) (Tropic.fork qq6 3 (fun h => Scale.R.val (dim r.tape) / Scale.R.val s.unit)
       (Tropic.fork qq6 4 (fun h => qq10) fun h => qq2)) }) 0 qq14 13 rfl rfl
     have qq52 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join qq6 (Scale.v r.G) (Scale.v r.L)) _ (@Tropic.Mag.negUnit qq6 _ _ (@Tropic.Mag.ofOne qq6 _ _ qq15))
     have qq58 := fun (qq1 : ¬Scale.Mod r.L (Scale.R.val (qq3 * (dim r.tape / s.unit)))) => have qq12 := (fun (qq8 : Tropic.Good qq6 false false qq9) => Tropic.Step.cmp_z qq6 (Scale.v r.L) qq10 qq7 qq1
       (@Tropic.Step.prod_left qq6 qq9 _ _ rfl qq8) :); have qq13 := (Tropic.Step.cmp_link qq6 (Scale.v r.G) qq9 qq7 (@Scale.R.mod r.G qq3) qq12 :); have qq22 := (Tropic.Mag.weak _ _ _ _ _ _ qq21 _ _ qq15 (@Scale.R.mod r.G
       (qq3 * (dim r.tape / s.unit))) (Tropic.Step.cmp_z qq6 (Scale.v r.L) qq10 qq7 qq1) (Tropic.Mag.leftMark _ _ _ _ qq17) :); have qq24 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq15 _ _ qq21 qq1 qq13 _ qq22 qq23 :); have qq26 := (fun
       (qq4 : ¬Tropic.Cmp qq6 (Scale.v r.G) qq2 qq7) => have qq18 := (Tropic.Mag.weak _ _ _ _ _ _ qq16 _ _ qq15 (@Scale.small_mod _ _ (@Cable.small r a)) (Tropic.Step.cmp_z _ _ _ _ qq4) (Tropic.Mag.rightMark _ _ _ _ qq17) :);
       have qq20 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq15 _ _ qq16 qq4 qq13 _ qq18 qq19 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq20 qq24) :) :); have qq27 := (Tropic.Op.impApp _ _ (@Scale.res_approx r.G qq2)
       (Classical.byContradiction qq26) :); have qq28 := (@Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v r.G) qq7 qq14) (@Iff.refl _) qq27 :); have qq34 := (Tropic.Mag.ofUnit _ _ (Scale.v r.L) _ (@Tropic.Mag.ofMul qq6 _ qq9 _
       (@Tropic.spot_intro qq6 _ 2 qq9 13 rfl rfl) _ _ (@Tropic.spot_intro qq6 _ 3 _ 13 rfl rfl) qq10 _ qq21 rfl (Tropic.Step.cmp_z qq6 (Scale.v r.L) qq10 qq7 qq1)) :); have qq38 := (fun (qq35 : Tropic.Good qq6 false false (Scale.R.val
       (dim r.tape) / Scale.R.val s.unit)) => have qq36 := (Tropic.Step.prod_right qq6 qq9 (Scale.R.val (dim r.tape) / Scale.R.val s.unit) qq10 rfl qq35 :); (Tropic.Step.cmp_z qq6 (Scale.v r.L) qq10 qq7 qq1 qq36 :) :);
       have qq39 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq6 _ 3 _ 13 rfl rfl) _ _ qq15 (@width r q s) qq38 (Tropic.Mag.rootMark qq6 (Scale.v r.L)) :); have qq44 := (fun (qq32 : Tropic.Cmp qq6 qq30 qq9 qq2) =>
       have qq40 := (Tropic.Mag.plus _ _ _ _ qq39 _ (@Tropic.Mag.weak qq6 _ _ qq30 qq9 _ (@Tropic.spot_intro qq6 _ 2 qq9 13 rfl rfl) qq2 _ qq16 qq32 qq12 (@Tropic.Mag.twoMark qq6 _)) :); have qq41 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.weak qq6 _ _ _ qq2 _ qq16 qq7 _ qq15 (@Scale.small_mod _ _ (@Cable.small r a)) (@Tropic.Step.cmp_link qq6 qq30 qq9 qq2 qq32 qq12) (@Tropic.Mag.rootMark qq6 _)) _ qq40 :); have qq42 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ qq33 _ qq34) _ qq41 :); have qq43 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq15 _ _ qq21 qq1 qq13 _ qq42 (@Tropic.checked qq6 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ qq43 :) :);
       have qq45 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq16 qq44 :); have qq50 := (fun (qq29 : ¬Tropic.Cmp qq6 qq30 qq9 qq14) => have qq47 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq46 qq29 :);
       have qq48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) qq45 (Tropic.Pack.spot (Nat.pow 13 0)) qq47 :); (Tropic.Lin.finish qq6
       ({ base := 13, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq14) (Tropic.fork qq6 1 (fun h => qq7) fun h => qq9)) (Tropic.fork qq6 3 (fun h => Scale.R.val (dim r.tape) / Scale.R.val s.unit) (Tropic.fork qq6 4 (fun h =>
       qq10) fun h => qq2)) }) false qq9 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro qq6 _ 2 qq9 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
       (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 0))))
       (Tropic.Lin.plus _ _ _ _ _ qq31 _ qq48) 0 (@Tropic.checked qq6 _ _ 13 rfl rfl) qq12 :) :); have qq51 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq50) qq12 :); have qq53 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join qq6
       (Scale.v r.G) (Scale.v r.L)) _ (@Tropic.Mag.ofMul qq6 _ qq9 _ (@Tropic.spot_intro qq6 _ 2 qq9 13 rfl rfl) _ _ (@Tropic.spot_intro qq6 _ 3 _ 13 rfl rfl) qq10 _ qq21 rfl (Tropic.Step.cmp_z qq6 (Scale.v r.L) qq10 qq7 qq1)) :);
       have qq54 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong qq6 _ _ _ qq7 _ qq15 qq10 _ qq21 qq1 qq13) _ (@Tropic.Mag.plus qq6 _ _ _ (@Tropic.Mag.weak qq6 _ _ _ _ _ (@Tropic.spot_intro qq6 _ 3 _ 13 rfl rfl) qq7 _ qq15
       (@width r q s) qq38 (Tropic.Mag.rightMark _ _ _ _ qq17)) _ (@Tropic.Mag.weak qq6 _ _ qq30 qq9 _ (@Tropic.spot_intro qq6 _ 2 qq9 13 rfl rfl) qq14 _ qq46 (Classical.byContradiction qq50) qq12 (@Tropic.Mag.twoMark qq6 _))) :);
       have qq55 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq52 _ qq53) _ qq54 :); have qq56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) qq28 qq51 _ qq55
       (@Tropic.checked qq6 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq56 qq24) :)
     exact Classical.byContradiction qq58)
  apply fit.of_le (bay a).dim_nonneg
  have leak (X : r.C.Obj) : X.dim = X.num.leak X.den := by
    rw [Zone.leak,inf_eq_right.mpr X.le]; rfl
  rw [leak,leak r.tape]
  refine (Zone.leak_image_le _ _ (plug a)).trans ?_
  rw [Zone.leak_pi (hW := by exact fun I_1 => plot_fun fun J r_1 x a => legal_auto r.tape.wire J) (hU := by exact fun I_1 => plot_fun fun J r_1 x a => legal_auto r.tape.num J)
    (hV := by exact fun I_1 => plot_fun fun J r_1 x a => legal_auto r.tape.den J) (fun _ : I => r.tape.num) (fun _ => r.tape.den),Scale.sum_const]

theorem sum_const (X : r.G.R) : Scale.sum (fun _ : s.hall.J => X) = s.count * X := by
  rw [Scale.sum_const]
  change r.G.res (hcard (HFin s.n)) * X = r.G.res s.n * X
  rw [hcard_hFin]

instance : Sized s.hall s.meter where
  fits a := by
    rw [Hall.box,Obj.dim_pi (hA := by exact fun I => Plot.app (Hall.legal_room (hall s) I) (legal_auto a I)) (s.hall.room a)]
    change s.meter.Fits (Scale.sum (fun _ => (bay a).dim))
    rw [s.sum_const]
    exact ((s.meter_span _ _).mpr (s.bay_size a).span).fits

theorem thin_slice {X : r.G.R} (fit : s.tune.Fits X) : s.meter.Span X 0 := by
  change (X / (s.count * s.unit)).val =ₐ[r.L.v] (0 : r.L.R).val
  rw [mul_comm,← div_div]
  change r.L.Mod (X / s.unit).val at fit
  unfold count
  (set_option backward.isDefEq.respectTransparency false in
   let qq2 : (Hy ℝ) := hnatCast s.n
   let qq3 := Scale.R.val (X / s.unit / Scale.res r.G qq2)
   have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
   let qq7 := Scale.R.val (Scale.res r.G qq2)
   have qq9 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v r.G) (Tropic.Step.one qq6) (qq2 - qq7)) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx _ qq2) (@mod r q s))
   have qq10 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v r.L) qq2 (Tropic.Step.one qq6)) (@Iff.refl _) (@long r q s)
   let qq11 := Tropic.Step.two qq6
   let qq13 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ qq3 (@Scale.R.val r.L 0)
   let qq14 : (Tropic.Basis qq6) := { base := 17, env := Tropic.fork qq6 3 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq2 - qq7) fun h => Tropic.Step.one qq6) (Tropic.fork qq6 2 (fun h => qq2) fun h => qq7)) (Tropic.fork qq6 5
     (Tropic.fork qq6 4 (fun h => qq13) fun h => Tropic.Step.zero qq6) (Tropic.fork qq6 6 (fun h => Scale.R.val (X / s.unit) / qq7) (Tropic.fork qq6 7 (fun h => Tropic.Op.inv qq6 qq7) fun h => Scale.R.val X / Scale.R.val s.unit))) }
   have qq15 := Tropic.spot_intro qq6 qq14 7 (Tropic.Op.inv qq6 qq7) 17 rfl rfl
   have qq18 := Tropic.spot_intro qq6 qq14 8 (Scale.R.val X / Scale.R.val s.unit) 17 rfl rfl
   have qq19 := Tropic.Op.divRow qq6 (Scale.R.val X / Scale.R.val s.unit) qq7
   have qq21 := Tropic.Lin.ofZero _ _ false qq13 _ (@Tropic.Lin.rzNeg qq6 qq14 _ (@Tropic.Lin.radd qq6 qq14 qq13 _ (Tropic.spot_intro qq6 qq14 4 qq13 17 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq14 5 _ 17 rfl rfl) _ _
     (@Tropic.spot_intro qq6 qq14 6 _ 17 rfl rfl) (@Tropic.Op.subRow qq6 _ _)))
   have qq22 := Tropic.spot_intro qq6 qq14 5 (Tropic.Step.zero qq6) 17 rfl rfl
   have qq23 := Tropic.Lin.ofGood _ _ false qq13 false _ _ qq22 rfl
   have qq35 := Tropic.spot_intro qq6 qq14 1 (Tropic.Step.one qq6) 17 rfl rfl
   have qq42 := Tropic.checked qq6 qq14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 17 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))))) 17 rfl rfl
   have qq50 := fun (qq48 : Tropic.Good qq6 true true qq2) => have qq49 := (Tropic.Step.sign_zero qq6 qq2 (trop_hnatCast s.n) qq48 :); (Tropic.Step.cmp_z _ _ _ _ qq10 qq49 :)
   have qq55 := Tropic.spot_intro qq6 qq14 0 (qq2 - qq7) 17 rfl rfl
   have qq56 := Tropic.Mag.strong _ _ (Scale.v r.G) _ _ _ qq35 _ _ (Tropic.spot_intro qq6 qq14 2 qq2 17 rfl rfl) qq10 (Tropic.Step.cmp_z _ _ _ _ qq9)
   have qq58 := Tropic.checked qq6 qq14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
   have qq60 := fun (qq1 : @Not (@AlmostEq (NSA.Obj.El (fixed ℝ)) _ _ (Scale.v r.L) qq3 (@Scale.R.val r.L 0))) => have qq27 := (fun (qq26 : ¬Tropic.Cmp qq6 (Scale.v r.L) (Tropic.Step.one qq6) qq13) => qq1 (@Iff.mpr _ _
     (@Iff.refl _) qq26) :); have qq28 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq27) (Tropic.Step.cmp_z _ _ _ _ qq9) :); have qq30 := (fun (qq20 : ¬Tropic.Cmp qq6 qq11 qq13 (Scale.R.val (X / s.unit) / qq7)) =>
     have qq24 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (@Tropic.spot_intro qq6 qq14 6 _ 17 rfl rfl) qq20 :); have qq25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 5)) qq23 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 6))) qq24 :); (Tropic.Lin.finish qq6 qq14 false qq13 true (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.spot_intro qq6 qq14 4 qq13 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))
     (Tropic.Lin.plus _ _ _ _ _ qq21 _ qq25) 0 (@Tropic.checked qq6 qq14 _ 17 rfl rfl) qq28 :) :); have qq31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq30) qq28 :); have qq32 := (Tropic.Mag.ofMul _ _ _ _ qq18 _ _ qq15 _ _
     (@Tropic.spot_intro qq6 qq14 6 _ 17 rfl rfl) qq19 qq31 :); have qq33 := (Tropic.Mag.ofUnit _ _ (Scale.v r.L) _ qq32 :); have qq36 := (Tropic.Mag.weak _ _ _ _ _ _ qq35 _ _ (Tropic.spot_intro qq6 qq14 4 qq13 17 rfl rfl)
     (Classical.byContradiction qq27) (Tropic.Step.cmp_z _ _ _ _ qq9) (Tropic.Mag.rootMark qq6 (Scale.v r.L)) :); have qq39 := (fun (qq37 : Tropic.Good qq6 false false (Scale.R.val X / Scale.R.val s.unit)) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction qq30) qq28 (@Tropic.Step.prod_left qq6 _ _ _ qq19 qq37) :); have qq40 := (Tropic.Mag.weak _ _ _ _ _ _ qq18 _ _ qq35 fit qq39 (Tropic.Mag.rootMark qq6 (Scale.v r.L)) :); have qq44 := (fun
     (qq8 : Tropic.Promo qq6 true qq2 qq7) => have qq12 := (Tropic.Step.cmp_link _ qq11 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq8) (Tropic.Step.cmp_z _ _ _ _ qq10) :); have qq16 := (Tropic.Mag.ofInv _ _ _ _
     (Tropic.spot_intro qq6 qq14 3 qq7 17 rfl rfl) _ _ qq15 (@Eq.refl (Hy ℝ) (Tropic.Op.inv qq6 qq7)) qq12 :); have qq17 := (Tropic.Mag.ofUnit _ _ (Scale.v r.L) _ (Tropic.Mag.negUnit _ _ _ qq16) :); have qq34 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit qq6 _ _ _ (@Tropic.Mag.ofOne qq6 _ _ (@Tropic.spot_intro qq6 _ 1 _ 17 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ qq17 _ qq33) :); have qq41 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq36 _ qq40) _
     (@Tropic.Mag.plus qq6 qq14 _ _ (@Tropic.Mag.weak qq6 qq14 _ qq11 qq2 _ (@Tropic.spot_intro qq6 qq14 2 qq2 17 rfl rfl) qq7 _ (Tropic.spot_intro qq6 qq14 3 qq7 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq8)
     (Tropic.Step.cmp_z _ _ _ _ qq10) (@Tropic.Mag.twoMark qq6 _)) _ (@Tropic.Mag.weak qq6 qq14 _ qq11 qq13 _ (Tropic.spot_intro qq6 qq14 4 qq13 17 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq14 6 _ 17 rfl rfl)
     (Classical.byContradiction qq30) qq28 (@Tropic.Mag.twoMark qq6 _))) :); have qq43 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq35 _ _ (Tropic.spot_intro qq6 qq14 2 qq2 17 rfl rfl) qq10 (Tropic.Step.cmp_z _ _ _ _ qq9) _
     (Tropic.Mag.plus _ _ _ _ qq34 _ qq41) qq42 :); (Tropic.Mag.finish _ _ qq43 :) :); have qq45 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq14 3 qq7 17 rfl rfl) qq44 :); have qq52 := (fun
     (qq4 : ¬Tropic.Promo qq6 true qq2 (qq2 - qq7)) => have qq46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) qq45 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))
     (@Tropic.Lin.ofNotPromo qq6 qq14 qq2 _ _ _ (@Tropic.spot_intro qq6 qq14 0 _ 17 rfl rfl) qq4) :); have qq47 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq6 _ _ qq2 _ (@Tropic.Lin.radd qq6 _ _ _
     (@Tropic.spot_intro qq6 _ 0 _ 17 rfl rfl) qq7 _ (@Tropic.spot_intro qq6 _ 3 qq7 17 rfl rfl) qq2 _ (@Tropic.spot_intro qq6 _ 2 qq2 17 rfl rfl) (@Tropic.Op.subRow qq6 qq2 qq7))) _ qq46 :); (Tropic.Lin.finish qq6 qq14 true qq2 true
     (Tropic.Pack.spot (Nat.pow 17 2)) (@Tropic.spot_intro qq6 _ 2 qq2 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))) qq47 0 (@Tropic.checked qq6 qq14 _ 17 rfl rfl) qq50 :) :);
     have qq53 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq52) :); have qq54 := (Tropic.Step.cmp_link _ qq11 _ _ qq53 (Tropic.Step.cmp_z _ _ _ _ qq10) :); have qq57 := (Tropic.Mag.plus _ _ _ _ qq56 _
     (@Tropic.Mag.weak qq6 qq14 _ qq11 qq2 _ (Tropic.spot_intro qq6 qq14 2 qq2 17 rfl rfl) _ _ qq55 qq53 (Tropic.Step.cmp_z _ _ _ _ qq10) (@Tropic.Mag.twoMark qq6 _)) :);
     have qq59 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq55 _ _ qq35 qq9 qq54 _ qq57 qq58 :); (Tropic.Mag.finish _ _ qq59 :)
   exact Classical.byContradiction qq60)

end Shoot
