-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Jets.Forward
public import OAI.NumberTheory.ShaFiniteness.Jets.Track

/-!
## Recording a transfer and its inverse

Use a matrix over the ring of bounded regular functions on the
residue disk. It specializes to the transfer and is invertible
already over that ring by unit determinant at the center. Hence
both the matrix and its inverse admit records by locally integral
polynomials over K along a track.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Classical

variable {E : Geo} {p : Nat.Primes} {d j k : ℕ} [NeZero d]
  {K : Amb} [NumberField K] [IsGalois ℚ K]
  {u : Param} {A : Arena E u K}
  {e : ℂ ≃+* Cp p} {P : Pt}

lemma packet_budget (need : A.Need p) (e : ℂ ≃+* Cp p) {H : Packet E d j}
    (hd : Dyad d) (hj : Dyad j) (hb : A.Avoid H.b) (hs : A.Avoid (H.b + d • P)) :
    H.Budget (.fin e) P 1 :=
  ⟨(E.slack_good e need.good).le, by simp,
    by rw [hd.unit need.good e,one_mul],
    by rw [Packet.α,(hb.dyad (hj.mul hd)).rho need e,one_mul],
    by rw [hs.rho need e,one_mul]⟩

lemma det_bound {H : Packet E d j} (h : H.Budget (.fin e) P 1) :
    (World.fin e).v (H.center P).det ≤ 1 := by
  let M : Block d j (ball e) := Matrix.of fun x y => ⟨H.center P x y,show (World.fin e).v _ ≤ 1 by
    simpa using h.bound x y⟩
  have eq : (ball e).subtype M.det = (H.center P).det := (ball e).subtype.map_det M
  rw [← eq]
  exact M.det.property

namespace Fixture.Site

variable {F : Fixture A d} (need : A.Need p)
include need

lemma budget (hp : F.Site P) (e : ℂ ≃+* Cp p) (hj : Dyad j) :
    (F.packet hj).Budget (.fin e) P 1 :=
  packet_budget need e F.dyad hj F.avoid hp.avoids

lemma det_eq (hp : F.Site P) (e : ℂ ≃+* Cp p) (hj : Dyad j) :
    (World.fin e).v ((F.packet hj).center P).det = 1 := by
  have h := det_bound (hp.budget need e hj)
  have back : ((F.packet hj).slide (hp.safe hj)).Budget (.fin e) (-P) 1 := by
    apply packet_budget need e F.dyad hj hp.avoids
    simpa [packet] using F.avoid
  have eq := congrArg Matrix.det ((F.packet hj).slide_back (hp.safe hj))
  rw [Matrix.det_mul, Matrix.det_one] at eq
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := World.v (World.fin e)
   let q3 := Matrix.det (Packet.center (packet F hj) P)
   let q4 := DFunLike.coe q2 q3
   let q5 := Real.log q4
   let q6 := Tropic.Step.one Mist.kit
   let q7 := Tropic.Op.sub Mist.kit q5 (Real.log q6)
   have q8 := @safe _ _ _ qi2 qi3 _ _ _ _ qi1 _ hp hj
   let q9 := Matrix.det (Packet.center (Packet.slide (packet F hj) q8) (-P))
   let q10 := DFunLike.coe q2 q9
   let q11 := Real.log q10
   let q12 := DFunLike.coe q2 (q9 * q3)
   let q13 := DFunLike.coe q2 1
   let q14 := Tropic.Op.add Mist.kit q11 q5
   let q15 := Tropic.Op.mul Mist.kit q10 q4
   let q16 := Real.log q15
   let q17 := Tropic.Op.sub Mist.kit q14 q16
   let q18 : (Tropic.Basis Mist.kit) := { base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q7) fun h => Real.log q6) (Tropic.fork Mist.kit 2 (fun h => q5) (Tropic.fork Mist.kit 3 (fun h =>
                                            Tropic.Op.sub Mist.kit q11 (Real.log q6)) fun h => q11))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log q12) fun h => Real.log q13) (Tropic.fork Mist.kit 7 (fun h => q14)
     (Tropic.fork Mist.kit 8 (fun h => q17) fun h => q16))) }
   have q19 := Tropic.spot_intro Mist.kit q18 3 (Tropic.Op.sub Mist.kit q11 (Real.log q6)) 23 rfl rfl
   have q20 := Tropic.spot_intro Mist.kit q18 1 (Real.log q6) 23 rfl rfl
   have q21 := Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ (Tropic.spot_intro Mist.kit q18 4 q11 23 rfl rfl) (Tropic.Op.subRow Mist.kit q11 (Real.log q6))
   have q22 := Tropic.spot_intro Mist.kit q18 6 (Real.log q13) 23 rfl rfl
   have q23 := Mist.Rule.eq_log _ _ (@congrArg _ ℝ _ _ (DFunLike.coe q2) eq)
   have q24 := Tropic.spot_intro Mist.kit q18 5 (Real.log q12) 23 rfl rfl
   have q25 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.req _ _ _ _ q24 _ _ q22 q23)
   have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 0 q7 23 rfl rfl) _ _ q20 _ _ (Tropic.spot_intro Mist.kit q18 2 q5 23 rfl rfl) (Tropic.Op.subRow Mist.kit q5 (Real.log q6))
   have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 4 q11 23 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 2 q5 23 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 7 q14 23 rfl rfl) rfl
   have q28 := Tropic.Lin.radd Mist.kit q18 q17 (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro Mist.kit q18 8 q17 23 rfl rfl) q16 (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro Mist.kit q18 9 q16 23 rfl rfl) q14
     (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro Mist.kit q18 7 q14 23 rfl rfl) (Tropic.Op.subRow Mist.kit q14 q16)
   have q29 := Tropic.Lin.rzNeg Mist.kit q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) q28
   have q30 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q18 _ _ q24 q16 _ (Tropic.spot_intro Mist.kit q18 9 q16 23 rfl rfl) (@Mist.Rule.eq_log q12 q15 (@Mist.Abs.mul _ _ q2 q9 q3)))
   have q31 := Mist.Rule.eq_log _ q6 (@Mist.Abs.one ℂ Complex.instField q2)
   have q32 := Tropic.Lin.rzPlus _ _ _ q30 _ (Tropic.Lin.req _ _ _ _ q22 _ _ q20 q31)
   have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q27 _ q29) _ q32
   have q34 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q26 _ q25) _ q33
   have q35 := Tropic.Step.of_zero Mist.kit (Real.log q6) true Real.log_one
   have q36 := Tropic.Lin.plus Mist.kit q18 true q7 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))))
     (Tropic.Lin.ofZero _ _ true q7 _ q34) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q20 q35)
   let q39 := Tropic.Op.sub Mist.kit q4 q6
   have q43 := Mist.Rule.eq_sign _ q6 true (@Mist.Abs.one ℂ Complex.instField q2)
   have q44 := Mist.Rule.eq_sign _ _ true (@congrArg _ ℝ _ _ (DFunLike.coe q2) eq)
   have q45 := Mist.Rule.eq_sign _ _ true (@Mist.Abs.mul ℂ Complex.instField q2 q9 q3)
   have q46 := And.left (@Mist.Abs.basic ℂ Complex.instField q2 q3)
   have q60 := And.left (@Mist.Abs.basic ℂ Complex.instField q2 q9)
   have q77 := fun (q1 : ¬q4 = 1) => have q42 := (fun (q38 : Tropic.Good Mist.kit true false q39) => have q40 := (Tropic.Step.sign_zero _ _ q38 (@Iff.mp _ _ (@Tropic.Op.leSub _ q4 q6) h) :); have q41 := (@Iff.mpr (q4 = 1)
     (Tropic.Good Mist.kit false false q39) (Tropic.Op.eqSub Mist.kit q4 q6) q40 :); (q1 q41 :) :); have q51 := (fun (q37 : Tropic.Good Mist.kit true true q10) => have q47 := (Tropic.Step.prod_sign Mist.kit q10 q4 q15
     (@Eq.refl ℝ q15) true false q37 q46 :); have q48 := (@Iff.mpr (Tropic.Good Mist.kit true true q12) (Tropic.Good Mist.kit true true q15) q45 q47 :); have q49 := (@Iff.mp (Tropic.Good Mist.kit true true q12)
     (Tropic.Good Mist.kit true true q13) q44 q48 :); have q50 := (@Iff.mp (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q6) q43 q49 :); (Mist.Rule.bridge_pn q4 q6 true q42 q50 q46 :) :);
     have q52 := (Mist.Rule.bridge_lr q10 q6 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q10 q6) (@det_bound E p d j qi1 e _ _ back)) q51 :); have q58 := (fun (q53 : Tropic.Good Mist.kit false false q10) =>
     have q54 := (Tropic.Step.prod_sign Mist.kit q10 q4 q15 (@Eq.refl ℝ q15) true false (Tropic.Step.of_zero Mist.kit q10 true q53) q46 :); have q55 := (@Iff.mpr (Tropic.Good Mist.kit true true q12)
     (Tropic.Good Mist.kit true true q15) q45 q54 :); have q56 := (@Iff.mp (Tropic.Good Mist.kit true true q12) (Tropic.Good Mist.kit true true q13) q44 q55 :); have q57 := (@Iff.mp (Tropic.Good Mist.kit true true q13)
     (Tropic.Good Mist.kit true true q6) q43 q56 :); (Mist.Rule.bridge_pn q4 q6 true q42 q57 q46 :) :); have q65 := (fun (q59 : Tropic.Good Mist.kit false false q4) => have q61 := (Tropic.Step.prod_sign Mist.kit q10 q4 q15
     (@Eq.refl ℝ q15) false true q60 (Tropic.Step.of_zero Mist.kit q4 true q59) :); have q62 := (@Iff.mpr (Tropic.Good Mist.kit true true q12) (Tropic.Good Mist.kit true true q15) q45 q61 :); have q63 := (@Iff.mp
     (Tropic.Good Mist.kit true true q12) (Tropic.Good Mist.kit true true q13) q44 q62 :); have q64 := (@Iff.mp (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q6) q43 q63 :);
     (Mist.Rule.bridge_pn q4 q6 true q42 q64 q46 :) :); have q66 := (Tropic.Step.prod_nz Mist.kit q10 q4 q15 rfl q58 q65 :); have q67 := (Tropic.Step.of_zero Mist.kit q17 false (Mist.Rule.log_mul _ _ _ rfl q66) :);
     have q68 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro Mist.kit q18 8 q17 23 rfl rfl) q67 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))
     (Tropic.Lin.ofGood _ _ true q7 true _ _ q19 q52) (Tropic.Pack.spot (Nat.pow 23 8)) q68 :); have q75 := (fun (q70 : Tropic.Good Mist.kit true true q4) => have q71 := (Tropic.Step.prod_sign Mist.kit q10 q4 q15
     (@Eq.refl ℝ q15) false true q60 q70 :); have q72 := (@Iff.mpr (Tropic.Good Mist.kit true true q12) (Tropic.Good Mist.kit true true q15) q45 q71 :); have q73 := (@Iff.mp (Tropic.Good Mist.kit true true q12)
     (Tropic.Good Mist.kit true true q13) q44 q72 :); have q74 := (@Iff.mp (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q6) q43 q73 :); (Mist.Rule.bridge_pn q4 q6 true q42 q74 q46 :) :);
     (Tropic.Lin.finish Mist.kit q18 true q7 false (Tropic.Pack.spot (Nat.pow 23 0)) (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot
        (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8))
        (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 23 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q69) 0 (@Tropic.checked _ q18 _ 23 rfl rfl) (Mist.Rule.bridge_sr q4 q6 false q42 q75) :)
   exact byContradiction q77)

variable {L : Dial E K e} (hc : F.Site L.center) (hj : Dyad j)
include hc hj

lemma clean (x y) : L.disk.Clean K ((F.packet hj).function x y) := by
  refine ⟨(F.based hj).function x y, ?_⟩
  apply (((hc.budget need e hj).function x y).mono (by simp)).restrict
  intro Q h
  simpa [Disk.mem_iff] using L.near h

def reservoir : Block d j (L.disk.algebra K) :=
  Matrix.of fun x y => ⟨_,hc.clean need hj x y⟩

lemma specialize (hm : P ∈ L.disk) {R : Type*} [CommRing R] [Algebra ℂ R] (a : Read E P R) :
    (Disk.read hm a).mapMatrix (hc.reservoir need hj) = (F.packet hj).transfer a := by
  have b := (hc.budget need e hj).near (Q := P) (by simpa using L.near hm)
  ext x y
  rw [(F.packet hj).transfer_eq b.clear]
  rfl

lemma unimodular : IsUnit (hc.reservoir need hj) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  apply L.unit
  change (World.fin e).v (Disk.read L.mem (Read.here E L.center) _) = 1
  rw [RingHom.map_det, hc.specialize]
  exact hc.det_eq need e hj

variable {I : Type*} [Finite I] {z : I → Pt} {Y : I → Polynomial ℂ}
    {a : I → Option (Arc E K)} (t : L.Track z Y a)
include t

lemma record (k : ℕ) (x y) :
    Record K e Y (fun i => F.spray (z i) (a i) hj k x y) := by
  simp only [spray, ← fun i => hc.specialize need hj (t.mem i) (along (z i) (a i) k)]
  exact t.record (hc.clean need hj x y) k

lemma record_inv (k : ℕ) (x y) :
    Record K e Y (fun i => Ring.inverse (F.spray (z i) (a i) hj k) x y) := by
  simp only [spray, ← fun i => hc.specialize need hj (t.mem i) (along (z i) (a i) k),
    ← map_inverse _ (hc.unimodular need hj)]
  exact t.record ((Ring.inverse (hc.reservoir need hj) x y).property) k

end Fixture.Site

section

variable {B : Type*} [Field B] {ι : Type*}

def LocalMat (v : FinEmb B p) (M : Matrix ι ι B) : Prop := ∀ x y, ‖v (M x y)‖ ≤ 1

def LocalBoth [Fintype ι] [DecidableEq ι] (v : FinEmb B p) (M : Matrix ι ι B) : Prop :=
  LocalMat v M ∧ LocalMat v (Ring.inverse M)

end

/-- Every K-element integral at `e` is integral at `v`. -/
def SameBall (e : ℂ ≃+* Cp p) (v : FinEmb K p) : Prop :=
  ∀ x : K, (x : ℂ) ∈ slice K e → ‖v x‖ ≤ 1

variable {v : FinEmb K p}

omit [NumberField K] [IsGalois ℚ K] in
lemma sameBall_of_ext (h : ∀ x : K, e x = v x) : SameBall e v :=
  fun _ hx => by rw [← h]; exact hx.2

omit [NumberField K] [IsGalois ℚ K] in
lemma Copy.lokal {ι : Type*} {M : Matrix ι ι K} {B : Matrix ι ι ℂ}
    (h : Copy M B) (hv : SameBall e v) (hb : ∀ x y, B x y ∈ slice K e) :
    LocalMat v M := fun x y => hv _ (by rw [h x y]; exact hb x y)

namespace Fixture

def LocalPath (F : Fixture A d) (v : FinEmb K p) (P : Pt) (a : Option (Arc E K)) : Prop :=
  ∀ j, Dyad j → ∀ k, LocalBoth v (F.forward P a j k)

namespace Site

variable {F : Fixture A d} (need : A.Need p)
include need

lemma localPath {L : Dial E K e} (hc : F.Site L.center)
    {I : Type*} [Finite I] {z : I → Pt} {Y : I → Polynomial ℂ}
    {a : I → Option (Arc E K)} (t : L.Track z Y a)
    (hv : SameBall e v) (i : I) (hi : F.Site (z i)) :
    F.LocalPath v (z i) (a i) := by
  intro j hj k
  exact ⟨(hi.forward_copy _ hj k).lokal hv
      (flat_mem (fun x y => (hc.record need hj t k x y).eval (t.node i))),
    (hi.forward_inv _ hj k).lokal hv
      (flat_mem (fun x y => (hc.record_inv need hj t k x y).eval (t.node i)))⟩

lemma local_none (hp : F.Site P) (v : FinEmb K p) : F.LocalPath v P none := by
  obtain ⟨e,he⟩ := extendFinite v
  let L := dial A e need hp.point
  exact localPath need hp (L.still (z := fun _ : Unit => P) (Y := fun _ => 0)
      (fun _ => rfl) L.mem hp.point (fun _ => zero_mem _)) (sameBall_of_ext he) () hp

end Site

end Fixture

end OAI.NumberTheory.ShaFiniteness.Jets
