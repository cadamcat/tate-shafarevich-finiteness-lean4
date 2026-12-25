-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Representation
public import OAI.NumberTheory.HeckeWeil.Flats.Sort

/-!
# Small-height calls and signs by deterministic circuits
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

open scoped Classical

variable {n w : ℕ}

/-- Verify payload by comparing the sorted source array with the target. -/
lemma valid_test (q : Query n w) :
    (called q).Valid ↔
      reorder (called q).dst (called q).dst = id ∧
      reorder (called q).dst (called q).src = (called q).tgt := by
  generalize called q = a
  unfold reorder
  constructor
  · rintro ⟨bij, payload⟩
    let σ := Equiv.ofBijective a.dst bij
    have h : a.dst ∘ σ.symm = id := funext σ.apply_symm_apply
    have e := Tuple.comp_sort_eq_comp_iff_monotone.mpr
      (show Monotone (a.dst ∘ σ.symm) by rw [h]; exact monotone_id)
    have d := e.symm.trans h
    refine ⟨d, funext fun i => ?_⟩
    exact (payload _).symm.trans (congrArg a.tgt (congrFun d i))
  · rintro ⟨d, p⟩
    constructor
    · exact (Function.Bijective.of_comp_iff _ (Tuple.sort a.dst).bijective).mp
        (by rw [d]; exact Function.bijective_id)
    · intro i
      obtain ⟨j, rfl⟩ := (Tuple.sort a.dst).surjective i
      exact (congrArg a.tgt (congrFun d j)).trans (congrFun p j).symm

def evalSign (q : Query n w) : SignType :=
  let a := called q
  if reorder a.dst a.dst = id ∧ reorder a.dst a.src = a.tgt then 1 else 0

lemma evalSign_cast (q : Query n w) : (evalSign q : ℚ) = valid q := by
  simp [valid, Call.eval, valid_test, evalSign, apply_ite (fun s : SignType => (s : ℚ))]

variable {c : Scale} (l : Level c)

/-- Solve every call in a finish. Using `reorder`; the squared-log overhead
for sorting will be affordable at final height. -/
def settle (x : Finish l.n l.w (Fin l.calls)) : SignType :=
  x.1 * ∏ i, evalSign (x.2 i)

lemma settle_cast (x : Finish l.n l.w (Fin l.calls)) :
    (settle l x : ℚ) = weight x := by
  simp only [settle, SignType.coe_mul, cast_sign_prod, evalSign_cast, weight]

set_option maxHeartbeats 4000000 in
lemma settle_gates (short : l.d = c.s) : Gates (settle l) l.cost := by
  (suffices q0 : OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (Level.calls l)) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 4) * width (Call (Level.n l) (Level.w l)) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + sortCost (Level.n l) (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 128) * (OfNat.ofNat (nat_lit 1) + Nat.clog (OfNat.ofNat (nat_lit 2))
     (Level.n l)) + width (Fin (Level.n l)) + width (Fin (Level.n l))) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width (Fin (Level.n l) → Fin (Level.n l)) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + (OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + sortCost (Level.n l) (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 128) * (OfNat.ofNat (nat_lit 1) + Nat.clog (OfNat.ofNat (nat_lit 2)) (Level.n l)) + width (Fin
     (Level.n l)) + width (Bits (Level.w l))) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 2) * width (Fin (Level.n l) → Bits (Level.w l))) + OfNat.ofNat (nat_lit 1) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * width SignType)) + OfNat.ofNat (nat_lit 65536) * Nat.card (Fin (Level.calls l))) + OfNat.ofNat (nat_lit 65536) ≤ Level.cost l from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Finite.of_fintype (Fin (Level.calls l)) (Fin.fintype (Level.calls l))
      have q3 := @Cost.own (Finish (Level.n l) (Level.w l) (Fin (Level.calls l))) instBusProd
      have q5 := @Cost.const (Finish (Level.n l) (Level.w l) (Fin (Level.calls l))) (Call (Level.n l) (Level.w l)) Call.bus (Deck.own (Finish (Level.n l) (Level.w l) (Fin (Level.calls l)))) (Call.idle (Level.n l) (Level.w l))
      have q6 := @Gates.getD _ _ (@Call.bus_pin (Level.n l) (Level.w l))
      have q7 := @Cost.own (Fin (Level.n l) × Fin (Level.n l)) instBusProd
      have q8 := Cost.pair (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q7) (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q7)
      have q9 := @Gates.reorder_wire (Level.n l) _ _ _ _ _ (@instFinitePinFin (Level.n l)) (@instFinitePinFin (Level.n l)) _ (Cost.map q8 (@Gates.fin_le (Level.n l)))
      have q13 := @Finite.of_fintype (Fin (Level.n l)) (Fin.fintype (Level.n l))
      have q15 := fun (q14 : Fin (Level.n l)) => @instFinitePinFin (Level.n l)
      have q16 := @Gates.eq_pin _ _ (@instFinitePinForall _ _ _ q13 q15)
      have q18 := @Finite.of_fintype (Fin (Level.w l)) (Fin.fintype (Level.w l))
      have q20 := @instFinitePinForall _ _ _ q18 (fun (q19 : Fin (Level.w l)) => instFinitePinBool)
      have q21 := @Gates.reorder_wire (Level.n l) _ _ _ _ _ (@instFinitePinFin (Level.n l)) q20 _ (Cost.map q8 (@Gates.fin_le (Level.n l)))
      have q25 := @instFinitePinForall _ _ _ q13 (fun (q24 : Fin (Level.n l)) => q20)
      have q32 := fun (q2 : Fin (Level.calls l)) => have q4 := (Cost.eval (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q3) q2 :); have q10 := (@Cost.last (Finish (Level.n l) (Level.w l) (Fin (Level.calls l))) (Call (Level.n l)
        (Level.w l)) Call.bus (Deck.own (Finish (Level.n l) (Level.w l) (Fin (Level.calls l)))) (fun s => called (s.2 q2)) :); have q11 := (Cost.map q10 (@Call.bus_proj_dst (Level.n l) (Level.w l)) :); have q12 := (@Cost.const (Finish
        (Level.n l) (Level.w l) (Fin (Level.calls l))) (Fin (Level.n l) → Fin (Level.n l)) instBusForall (Deck.add (Deck.own (Finish (Level.n l) (Level.w l) (Fin (Level.calls l)))) fun s => called (s.2 q2)) id :); have q17 := (Cost.map
        (Cost.pair (Cost.map (Cost.pair q11 q11) q9) q12) q16 :); have q22 := (Cost.map (@Cost.pair _ _ _ _ _ _ _ _ _ _ q11 (@Cost.map _ _ _ _ _ _ _ _ _ _ q10 (@Call.bus_proj_src _ _))) q21 :); have q23 := (Cost.pair q22
        (@Cost.map _ _ _ _ _ _ _ _ _ _ q10 (@Call.bus_proj_tgt _ _)) :); have q26 := (Cost.pair q17 (Cost.map q23 (@Gates.eq_pin _ _ q25)) :); have q27 := (@Cost.const (Finish (Level.n l) (Level.w l) (Fin
        (Level.calls l))) SignType instBusSignType (Deck.add (Deck.own (Finish (Level.n l) (Level.w l) (Fin (Level.calls l)))) fun s => called (s.2 q2)) 1 :); have q28 := (@Cost.const (Finish (Level.n l) (Level.w l) (Fin
        (Level.calls l))) SignType instBusSignType (Deck.add (Deck.own (Finish (Level.n l) (Level.w l) (Fin (Level.calls l)))) fun s => called (s.2 q2)) 0 :); have q29 := (@Cost.itePin _ _ _ _ _ _ _ _ _ _ _ instFinitePinSignType
        (Cost.map q26 Gates.andProp) q27 q28 :); have q30 := (Cost.map (Cost.pair q4 q5) q6 :);
        (@Cost.bind (Finish (Level.n l) (Level.w l) (Fin (Level.calls l))) (0 + 0 + 4 * width (Call (Level.n l) (Level.w l))) (0 + 0 + (0 + 0) + sortCost (Level.n l) (0 + 0 + 128 * (1 + Nat.clog 2 (Level.n l)) + width (Fin
           (Level.n l)) + width (Fin (Level.n l))) + 0 + 2 * width (Fin (Level.n l) → Fin (Level.n l)) + (0 + 0 + (0 + 0) + sortCost (Level.n l) (0 + 0 + 128 * (1 + Nat.clog 2 (Level.n l)) + width (Fin (Level.n l)) + width (Bits
           (Level.w l))) + (0 + 0) + 2 * width (Fin (Level.n l) → Bits (Level.w l))) + 1 + (0 + 0) + 4 * width SignType) (Call (Level.n l) (Level.w l)) SignType Call.bus instBusSignType (Deck.own (Finish (Level.n l) (Level.w l) (Fin
           (Level.calls l)))) (fun s => called (s.2 q2)) (fun s => if reorder ((fun s => called (s.2 q2)) s).dst ((fun s => called (s.2 q2)) s).dst = id ∧ reorder ((fun s => called (s.2 q2)) s).dst ((fun s => called
           (s.2 q2)) s).src = ((fun s => called (s.2 q2)) s).tgt then 1 else 0) q30 q29 :)
      have q33 := @Cost.lam (Finish (Level.n l) (Level.w l) (Fin (Level.calls l))) (Fin (Level.calls l)) (Deck.own (Finish (Level.n l) (Level.w l) (Fin (Level.calls l)))) q1 (fun i => SignType) _ (fun s i => evalSign (s.2 i)) (fun i =>
        0 + 0 + 4 * width (Call (Level.n l) (Level.w l)) + (0 + 0 + (0 + 0) + sortCost (Level.n l) (0 + 0 + 128 * (1 + Nat.clog 2 (Level.n l)) + width (Fin (Level.n l)) + width (Fin (Level.n l))) + 0 + 2 * width (Fin (Level.n l) → Fin
        (Level.n l)) + (0 + 0 + (0 + 0) + sortCost (Level.n l) (0 + 0 + 128 * (1 + Nat.clog 2 (Level.n l)) + width (Fin (Level.n l)) + width (Bits (Level.w l))) + (0 + 0) + 2 * width (Fin (Level.n l) → Bits
        (Level.w l))) + 1 + (0 + 0) + 4 * width SignType)) q32
      have q34 := Cost.pair (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q3) (Cost.map q33 (@Gates.prod_sign _ q1 Finset.univ))
      have q35 := Cost.map q34 Gates.mul_sign
      exact @Cost.le _ _ _ _ _ _ (settle l) q35 q0))
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Level.calls l
   have q3 := @Finite.of_fintype (Fin q2) (Fin.fintype q2)
   let q4 := 4 * width (Call (Level.n l) (Level.w l))
   let q5 := 0 + 0 + q4
   let q6 := 1 + Nat.clog 2 (Level.n l)
   let q7 := 128 * q6
   let q8 := 0 + 0 + q7
   let q9 := width (Fin (Level.n l))
   let q10 := q8 + q9
   let q11 := q10 + q9
   let q12 := sortCost (Level.n l) q11
   let q13 := 0 + 0 + (0 + 0) + q12
   let q14 := q13 + 0
   let q15 := width (Fin (Level.n l) → Fin (Level.n l))
   let q16 := 2 * q15
   let q17 := q14 + q16
   let q18 := width (Fin (Level.w l) → Bool)
   let q19 := q10 + q18
   let q20 := sortCost (Level.n l) q19
   let q21 := 0 + 0 + (0 + 0) + q20
   let q22 := q21 + (0 + 0)
   let q23 := width (Fin (Level.n l) → Fin (Level.w l) → Bool)
   let q24 := 2 * q23
   let q25 := q22 + q24
   let q26 := q17 + q25
   let q27 := q26 + 1
   let q28 := q27 + (0 + 0)
   let q29 := q28 + 4 * width SignType
   let q30 := q5 + q29
   let q31 := tally fun (i : Fin q2) => q30
   let q32 := 65536 * Nat.card (Fin q2)
   let q33 := q31 + q32
   let q34 := 0 + q33
   let q35 := q34 + 65536
   let q37 := Oom.V l.GBits
   let q38 := Oom.dot (Int.ofNat 1) q37 Oom.dotZ
   let q39 := Oom.dot (Int.negSucc 35000000000000000000000000000000000000000000000000350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034) Oom.dotU q38
   let q41 := Oom.dot (Int.negSucc 0) q37 Oom.dotZ
   let q42 := Oom.dot (Int.ofNat 0) Oom.dotU q41
   let q43 := Oom.dot (Int.ofNat 109000000000000000000000000000000000000000000000001050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000105) Oom.dotU (Oom.dot
     (Int.negSucc 3) q37 Oom.dotZ)
   have q46 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 35000000000000000000000000000000000000000000000000350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035)
   have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 q37 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q48 := @Eq.refl ℤ (Int.negSucc 35000000000000000000000000000000000000000000000000350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034)
   have q49 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 0)
     (Int.negSucc 35000000000000000000000000000000000000000000000000350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034) (Int.negSucc 0) q48
   have q51 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 31000000000000000000000000000000000000000000000000350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035)
   have q52 := Oom.fuse_cancel _ _ _ _ _ _ q51 q37 (Int.negSucc 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q53 := @Eq.refl ℤ (Int.negSucc 31000000000000000000000000000000000000000000000000350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034)
   have q54 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 109000000000000000000000000000000000000000000000001050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000105)
     (Int.negSucc 35000000000000000000000000000000000000000000000000350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034) (Int.negSucc 0) q53
   have q56 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 8) (Int.ofNat 280000000000000000000000000000000000000000000000002800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000315)
   have q57 := Oom.fuse_cancel _ _ _ _ _ _ q56 q37 (Int.negSucc 7) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q58 := @Eq.refl ℤ (Int.negSucc 280000000000000000000000000000000000000000000000002800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000314)
   have q59 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.negSucc 34)
     (Int.negSucc 35000000000000000000000000000000000000000000000000350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034) (Int.negSucc 0) q58
   have q63 := fun (q36 : Oom.Miss false q39 → False) (q40 : Oom.Miss true q42 → Oom.Miss true q43 → Oom.Miss true (Oom.dot (Int.negSucc 34) Oom.dotU (Oom.dot (Int.negSucc 7) q37 Oom.dotZ)) → False) => have q61 := (fun
     (q45 : Oom.Holds false q39) => have q50 := (Oom.fuse_pos _ _ _ _ _ _ q49 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q45 :); have q55 := (Oom.fuse_pos _ _ _ _ _ _ q54
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q45 :); have q60 := (Oom.fuse_pos _ _ _ _ _ _ q59 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _
     (Oom.miss_neg true (Int.negSucc 0) rfl) q45 :); (q40 q50 q55 q60 :) :); (Oom.pivot _ _ (fun (q44 : Oom.Miss false q39) => q36 q44) q61 :)
   let q65 := Oom.dot (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) Oom.dotU q38
   let q67 := Oom.dot (Int.negSucc 0) Oom.dotU q41
   have q71 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q72 := Oom.fuse_cancel _ _ _ _ _ _ q71 q37 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q73 := @Eq.refl ℤ (Int.negSucc 140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q74 := Oom.fuse_both _ _ _ _ _ _ q72 Oom.dotU (Int.negSucc 0) (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q73
   have q76 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 2058823529411764705882352941176470588235294117647079411764705882352941456470588235294117647058823529411764705882352941176470588235294117647058823529411764705882355)
   have q77 := Oom.fuse_cancel _ _ _ _ _ _ q76 q37 (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q78 := @Eq.refl ℤ (Int.negSucc 2058823529411764705882352941176470588235294117647079411764705882352941456470588235294117647058823529411764705882352941176470588235294117647058823529411764705882354)
   have q79 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.negSucc 2058823529411764705882352941176470588235294117647079411764705882352941176470588235294117647058823529411764705882352941176470588235294117647058823529411764705882354)
     (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q78
   have q81 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 31) (Int.ofNat 1400000000000000000004340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140)
   have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 q37 (Int.negSucc 30) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q83 := @Eq.refl ℤ (Int.negSucc 1400000000000000000004340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000139)
   have q84 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.negSucc 1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000139)
     (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q83
   have q88 := fun (q64 : Oom.Miss false q65 → False) (q66 : Oom.Miss false q39 → Oom.Miss false q67 → Oom.Miss false (Oom.dot
     (Int.negSucc 2058823529411764705882352941176470588235294117647079411764705882352941176470588235294117647058823529411764705882352941176470588235294117647058823529411764705882354) Oom.dotU (Oom.dot
     (Int.negSucc 1) q37 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000139) Oom.dotU (Oom.dot
     (Int.negSucc 30) q37 Oom.dotZ)) → False) (q68 : Oom.Miss false q39) => have q86 := (fun (q70 : Oom.Holds false q65) => have q75 := (Oom.fuse_pos _ _ _ _ _ _ q74 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _
     (Oom.miss_neg false (Int.negSucc 0) rfl) q70 :); have q80 := (Oom.fuse_pos _ _ _ _ _ _ q79 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q70 :);
     have q85 := (Oom.fuse_pos _ _ _ _ _ _ q84 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q70 :); (q66 q68 q75 q80 q85 :) :);
     (Oom.pivot _ _ (fun (q69 : Oom.Miss false q65) => q64 q69) q86 :)
   let q90 := Oom.V l.dBits
   let q91 := Oom.dot (Int.ofNat 1) q90 Oom.dotZ
   let q92 := Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) Oom.dotU q91
   let q94 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 139) q90 q38)
   have q98 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 140) (Int.ofNat 1)
   have q99 := Oom.fuse_left _ _ _ _ _ _ q98 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q100 := Oom.fuse_cancel _ _ _ _ _ _ q99 q90 (Int.negSucc 139) (Int.ofNat 1) rfl
   have q101 := Oom.fuse_both _ _ _ _ _ _ q100 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
   have q105 := fun (q89 : Oom.Miss false q92 → False) (q93 : Oom.Miss false q94 → False) (q95 : Oom.Miss false q65) => have q103 := (fun (q97 : Oom.Holds false q92) =>
     have q102 := (Oom.fuse_pos _ _ _ _ _ _ q101 rfl rfl rfl false _ q95 q97 :); (q93 q102 :) :); (Oom.pivot _ _ (fun (q96 : Oom.Miss false q92) => q89 q96) q103 :)
   let q107 := Oom.V c.S
   let q108 := Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) q107 Oom.dotZ)
   have q113 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q114 := Oom.fuse_left _ _ _ _ _ _ q113 q90 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q115 := Oom.fuse_cancel _ _ _ _ _ _ q114 q107 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q116 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
   have q120 := fun (q106 : Oom.Miss false q108 → False) (q109 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q107 q91)) → False) (q110 : Oom.Miss false q92) => have q118 := (fun (q112 : Oom.Holds false q108) =>
     have q117 := (Oom.fuse_pos _ _ _ _ _ _ q116 rfl rfl rfl false _ q110 q112 :); (q109 q117 :) :); (Oom.pivot _ _ (fun (q111 : Oom.Miss false q108) => q106 q111) q118 :)
   let q122 := Oom.V (shield 1000000000000000000 * c.dS)
   have q124 := fun (q121 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q107 (Oom.dot (Int.negSucc 0) q122 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q122 q107 _ _ rfl) q121)
   have q125 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   have q126 := Oom.fuse_left _ _ _ _ _ _ q125 q122 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q127 := Oom.fuse_cancel _ _ _ _ _ _ q126 q107 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q128 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q129 := Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q128
   have q130 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
   have q131 := Oom.fuse_left _ _ _ _ _ _ q130 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q132 := Oom.fuse_cancel _ _ _ _ _ _ q131 q122 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q133 := Oom.fuse_both _ _ _ _ _ _ q132 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q128
   let q135 := Oom.V (shield 1000000000000000000 * c.R)
   have q137 := fun (q134 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q135 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q135 _ _ _ rfl) q134)
   let q139 := Oom.V (shield 1000000000000000000 * c.R0)
   have q141 := fun (q138 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q139 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q139 _ _ _ rfl) q138)
   have q142 := Oom.fuse_cancel _ _ _ _ _ _ q113 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q143 := Oom.fuse_both _ _ _ _ _ _ q142 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
   let q145 := Oom.V (shield 1000000000000000000 * c.M)
   have q147 := fun (q144 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q145 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q145 _ _ _ rfl) q144)
   have q148 := Oom.fuse_cancel _ _ _ _ _ _ q113 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q149 := Oom.fuse_both _ _ _ _ _ _ q148 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
   have q152 := fun (q150 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q150)
   have q153 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
   have q154 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q153)
   have q155 := Oom.fuse_cancel _ _ _ _ _ _ q113 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q156 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
   have q157 := Oom.fuse_pos _ _ _ _ _ _ q156 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q154
   have q158 := Oom.fuse_left _ _ _ _ _ _ q125 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q159 := Oom.fuse_cancel _ _ _ _ _ _ q158 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
   have q161 := Oom.fuse_neg _ _ _ _ _ _ q160 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q157
   have q162 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q152 q161)
   have q163 := Oom.fuse_pos _ _ _ _ _ _ q149 rfl rfl rfl true _ Oom.miss_zero q162
   have q164 := Oom.fuse_left _ _ _ _ _ _ q130 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q165 := Oom.fuse_cancel _ _ _ _ _ _ q164 q145 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q166 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
   have q167 := Oom.fuse_both _ _ _ _ _ _ q165 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q166
   have q168 := Oom.fuse_neg _ _ _ _ _ _ q167 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q163
   have q169 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q145 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (@shield_eq _)) q168
   have q170 := Oom.fuse_cancel _ _ _ _ _ _ q113 q145 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q171 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
   have q172 := Oom.fuse_pos _ _ _ _ _ _ q171 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q169)
   have q173 := Oom.fuse_left _ _ _ _ _ _ q125 q145 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q174 := Oom.fuse_cancel _ _ _ _ _ _ q173 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q175 := Oom.fuse_both _ _ _ _ _ _ q174 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q166
   have q176 := Oom.fuse_neg _ _ _ _ _ _ q175 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q172
   have q177 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q147 q176)
   have q178 := Oom.fuse_pos _ _ _ _ _ _ q143 rfl rfl rfl true _ Oom.miss_zero q177
   have q179 := Oom.fuse_left _ _ _ _ _ _ q130 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q180 := Oom.fuse_cancel _ _ _ _ _ _ q179 q139 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q181 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
   have q182 := Oom.fuse_both _ _ _ _ _ _ q180 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q181
   have q183 := Oom.fuse_neg _ _ _ _ _ _ q182 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q178
   have q184 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q139 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (@shield_eq _)) q183
   have q185 := Oom.fuse_cancel _ _ _ _ _ _ q113 q139 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q186 := Oom.fuse_both _ _ _ _ _ _ q185 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
   have q187 := Oom.fuse_pos _ _ _ _ _ _ q186 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q184)
   have q188 := Oom.fuse_left _ _ _ _ _ _ q125 q139 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q189 := Oom.fuse_cancel _ _ _ _ _ _ q188 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q190 := Oom.fuse_both _ _ _ _ _ _ q189 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q181
   have q191 := Oom.fuse_neg _ _ _ _ _ _ q190 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q187
   have q192 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q141 q191)
   have q193 := Oom.fuse_cancel _ _ _ _ _ _ q113 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q194 := Oom.fuse_both _ _ _ _ _ _ q193 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
   have q195 := Oom.fuse_pos _ _ _ _ _ _ q194 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q192
   have q196 := Oom.fuse_left _ _ _ _ _ _ q130 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q197 := Oom.fuse_cancel _ _ _ _ _ _ q196 q135 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q198 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
   have q199 := Oom.fuse_both _ _ _ _ _ _ q197 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q198
   have q200 := Oom.fuse_neg _ _ _ _ _ _ q199 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q195
   have q201 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q135 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (@shield_eq _)) q200
   have q202 := Oom.fuse_cancel _ _ _ _ _ _ q113 q135 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q203 := Oom.fuse_both _ _ _ _ _ _ q202 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.ofNat 0) rfl
   have q204 := Oom.fuse_pos _ _ _ _ _ _ q203 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q201)
   have q205 := Oom.fuse_left _ _ _ _ _ _ q125 q135 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q206 := Oom.fuse_cancel _ _ _ _ _ _ q205 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q207 := Oom.fuse_both _ _ _ _ _ _ q206 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q198
   have q208 := Oom.fuse_neg _ _ _ _ _ _ q207 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q204
   have q209 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q137 q208)
   have q210 := Oom.fuse_cancel _ _ _ _ _ _ q113 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q211 := Oom.fuse_both _ _ _ _ _ _ q210 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.ofNat 0) rfl
   have q212 := Oom.fuse_pos _ _ _ _ _ _ q211 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q209
   have q213 := Oom.fuse_neg _ _ _ _ _ _ q133 rfl rfl rfl false false q212
   have q214 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q122 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (@shield_eq _)) q213
   have q215 := Oom.fuse_cancel _ _ _ _ _ _ q113 q122 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q216 := Oom.fuse_both _ _ _ _ _ _ q215 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
   have q217 := Oom.fuse_pos _ _ _ _ _ _ q216 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q214)
   have q218 := Oom.fuse_neg _ _ _ _ _ _ q129 rfl rfl rfl false false q217
   let q220 := Oom.L l.d
   let q221 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q220 (Oom.dot (Int.negSucc 0) q107 Oom.dotZ))
   let q223 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q220 q91)
   have q227 := Oom.fuse_right _ _ _ _ _ _ q114 q107 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q228 := Oom.fuse_cancel _ _ _ _ _ _ q227 q220 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q233 := fun (q219 : Oom.Miss false q221 → False) (q222 : Oom.Miss false q223 → False) (q224 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q107 q91))) => have q231 := (fun (q226 : Oom.Holds false q221) =>
     have q230 := (Oom.fuse_pos _ _ _ _ _ _ q229 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q224 q226 :); (q222 q230 :) :); (Oom.pivot _ _ (fun (q225 : Oom.Miss false q221) => q219 q225) q231 :)
   let q235 := Oom.L (2 ^ c.S)
   let q236 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q235 (Oom.dot (Int.negSucc 0) q107 Oom.dotZ))
   let q238 := Oom.dot (Int.ofNat 1) q220 Oom.dotZ
   have q242 := Oom.fuse_right _ _ _ _ _ _ q113 q107 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q243 := Oom.fuse_left _ _ _ _ _ _ q242 q220 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q244 := Oom.fuse_cancel _ _ _ _ _ _ q243 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q245 := Oom.fuse_both _ _ _ _ _ _ q244 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q249 := fun (q234 : Oom.Miss false q236 → False) (q237 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q235 q238)) → False) (q239 : Oom.Miss false q221) => have q247 := (fun (q241 : Oom.Holds false q236) =>
     have q246 := (Oom.fuse_pos _ _ _ _ _ _ q245 rfl rfl rfl false _ q239 q241 :); (q237 q246 :) :); (Oom.pivot _ _ (fun (q240 : Oom.Miss false q236) => q234 q240) q247 :)
   have q250 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
   let q252 := Oom.L c.s
   let q253 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q252 (Oom.dot (Int.negSucc 0) q235 Oom.dotZ))
   have q258 := Oom.fuse_left _ _ _ _ _ _ q113 q220 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q259 := Oom.fuse_right _ _ _ _ _ _ q258 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q260 := Oom.fuse_cancel _ _ _ _ _ _ q259 q252 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q261 := Oom.fuse_both _ _ _ _ _ _ q260 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q265 := fun (q251 : Oom.Miss false q253 → False) (q254 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q252 q238)) → False) (q255 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q235 q238))) => have q263 := (fun (q257 : Oom.Holds false q253) => have q262 := (Oom.fuse_pos _ _ _ _ _ _ q261 rfl rfl rfl false _ q255 q257 :); (q254 q262 :) :);
     (Oom.pivot _ _ (fun (q256 : Oom.Miss false q253) => q251 q256) q263 :)
   have q268 := fun (q266 : Oom.Miss false q253) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q235 q252 _ _ rfl) q266)
   have q269 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ short))
   have q270 := Oom.combine _ _ _ q249 q250 (Oom.combine _ _ _ q265 q268 q269)
   have q271 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Level.d_pow c l))
   have q272 := Oom.fuse_right _ _ _ _ _ _ q125 q90 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q273 := Oom.L (2 ^ l.dBits)
   have q274 := Oom.fuse_left _ _ _ _ _ _ q272 q273 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q275 := Oom.fuse_cancel _ _ _ _ _ _ q274 q220 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q276 := Oom.fuse_both _ _ _ _ _ _ q275 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q277 := Oom.fuse_cancel _ _ _ _ _ _ q113 q90 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q278 := Oom.fuse_cancel _ _ _ _ _ _ q277 q273 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q279 := Oom.fuse_both _ _ _ _ _ _ q278 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q280 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ l.dBits :))
   have q281 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q273 q91)) q280
   have q282 := Oom.fuse_pos _ _ _ _ _ _ q279 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q281
   have q283 := Oom.fuse_neg _ _ _ _ _ _ q276 rfl rfl rfl false false q282
   have q284 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q220 (Oom.dot (Int.ofNat 1) q273 Oom.dotZ)))) _ q271 q283
   have q285 := Oom.combine _ _ _ q120 (Oom.FM.Forward.lift1 _ _ q124 q218) (Oom.combine _ _ _ q233 q270 q284)
   let q287 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q273 (Oom.dot (Int.negSucc 0) q90 Oom.dotZ))
   have q292 := Oom.fuse_right _ _ _ _ _ _ q99 q90 (Int.negSucc 0) (Int.negSucc 139) rfl
   have q293 := Oom.fuse_cancel _ _ _ _ _ _ q292 q273 (Int.negSucc 139) (Int.ofNat 1) rfl
   have q294 := Oom.fuse_both _ _ _ _ _ _ q293 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q298 := fun (q286 : Oom.Miss false q287 → False) (q288 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 139) q273 q38)) → False) (q289 : Oom.Miss false q94) => have q296 := (fun (q291 : Oom.Holds false q287) =>
     have q295 := (Oom.fuse_pos _ _ _ _ _ _ q294 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q289 q291 :); (q288 q295 :) :); (Oom.pivot _ _ (fun (q290 : Oom.Miss false q287) => q286 q290) q296 :)
   have q299 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ l.dBits :))
   let q301 := Oom.dot (Int.negSucc 0) q273 Oom.dotZ
   let q302 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q220 q301)
   have q307 := Oom.fuse_right _ _ _ _ _ _ q99 q273 (Int.negSucc 0) (Int.negSucc 139) rfl
   have q308 := Oom.fuse_cancel _ _ _ _ _ _ q307 q220 (Int.negSucc 139) (Int.ofNat 1) rfl
   have q309 := Oom.fuse_both _ _ _ _ _ _ q308 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q313 := fun (q300 : Oom.Miss false q302 → False) (q303 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 139) q220 q38)) → False) (q304 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 139) q273 q38))) => have q311 := (fun (q306 : Oom.Holds false q302) => have q310 := (Oom.fuse_pos _ _ _ _ _ _ q309 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q304 q306 :); (q303 q310 :) :);
     (Oom.pivot _ _ (fun (q305 : Oom.Miss false q302) => q300 q305) q311 :)
   have q315 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Level.d_pow c l))
   have q317 := fun (q314 : Oom.Miss false q302) => Oom.Laws.L_leRow _ _ q315 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q273 q220 _ q301 rfl) q314)
   let q319 := Oom.L (c.s ^ shield 140)
   let q320 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q319 (Oom.dot (Int.negSucc 139) q220 Oom.dotZ))
   have q325 := Oom.fuse_left _ _ _ _ _ _ q113 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q326 := Oom.fuse_right _ _ _ _ _ _ q325 q220 (Int.negSucc 139) (Int.negSucc 139) rfl
   have q327 := Oom.fuse_cancel _ _ _ _ _ _ q326 q319 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q328 := Oom.fuse_both _ _ _ _ _ _ q327 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q332 := fun (q318 : Oom.Miss false q320 → False) (q321 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q319 q38)) → False) (q322 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 139) q220 q38))) => have q330 := (fun (q324 : Oom.Holds false q320) => have q329 := (Oom.fuse_pos _ _ _ _ _ _ q328 rfl rfl rfl false _ q322 q324 :); (q321 q329 :) :);
     (Oom.pivot _ _ (fun (q323 : Oom.Miss false q320) => q318 q323) q330 :)
   have q333 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ shield 140 :)) _ (shield_eq 140) (@Eq.refl Bool true)
   have q334 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 140)
   have q335 := Oom.fuse_right _ _ _ _ _ _ q334 q220 (Int.negSucc 139) (Int.ofNat 1) rfl
   have q336 := Oom.fuse_left _ _ _ _ _ _ q335 q252 (Int.negSucc 139) (Int.negSucc 0) rfl
   have q337 := Oom.fuse_cancel _ _ _ _ _ _ q336 q319 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q338 := Oom.fuse_both _ _ _ _ _ _ q337 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q340 := Oom.dot (Int.negSucc 0) q220 Oom.dotZ
   have q342 := fun (q339 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q252 q340))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ short) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q220 q252 _ q340 rfl) q339)
   have q343 := Oom.fuse_cancel _ _ _ _ _ _ q113 q220 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q344 := Oom.fuse_cancel _ _ _ _ _ _ q343 q252 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q345 := Oom.fuse_both _ _ _ _ _ _ q344 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q346 := Oom.fuse_pos _ _ _ _ _ _ q345 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q342)
   have q347 := Oom.fuse_neg _ _ _ _ _ _ q338 rfl rfl rfl false false q346
   have q348 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q319 (Oom.dot (Int.negSucc 139) q252 Oom.dotZ)))) _ q333 q347
   let q350 := Oom.L l.G
   let q351 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q350 (Oom.dot (Int.negSucc 0) q319 Oom.dotZ))
   have q356 := Oom.fuse_right _ _ _ _ _ _ q325 q319 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q357 := Oom.fuse_cancel _ _ _ _ _ _ q356 q350 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q358 := Oom.fuse_both _ _ _ _ _ _ q357 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q362 := fun (q349 : Oom.Miss false q351 → False) (q352 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q350 q38)) → False) (q353 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q319 q38))) => have q360 := (fun (q355 : Oom.Holds false q351) => have q359 := (Oom.fuse_pos _ _ _ _ _ _ q358 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q353 q355 :); (q352 q359 :) :);
     (Oom.pivot _ _ (fun (q354 : Oom.Miss false q351) => q349 q354) q360 :)
   have q365 := fun (q363 : Oom.Miss false q351) => Oom.Laws.L_leRow _ _ (@Level.G_low c l) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q319 q350 _ _ rfl) q363)
   have q366 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Level.G_pow c l))
   have q367 := Oom.fuse_right _ _ _ _ _ _ q125 q37 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q368 := Oom.fuse_left _ _ _ _ _ _ q367 (Oom.L (2 ^ l.GBits) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q369 := Oom.fuse_cancel _ _ _ _ _ _ q368 q350 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q370 := Oom.fuse_both _ _ _ _ _ _ q369 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q371 := Oom.fuse_cancel _ _ _ _ _ _ q113 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q372 := Oom.fuse_cancel _ _ _ _ _ _ q371 (Oom.L (2 ^ l.GBits) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q373 := Oom.fuse_both _ _ _ _ _ _ q372 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q374 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ l.GBits :))
   have q375 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ l.GBits)) q38) :) q374
   have q376 := Oom.fuse_pos _ _ _ _ _ _ q373 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q375
   have q377 := Oom.fuse_neg _ _ _ _ _ _ q370 rfl rfl rfl false false q376
   have q378 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q350 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ l.GBits)) Oom.dotZ))) :) _ q366 q377
   have q379 := Oom.combine _ _ _ q332 q348 (Oom.combine _ _ _ q362 q365 q378)
   have q380 := Oom.combine _ _ _ q298 q299 (Oom.combine _ _ _ q313 q317 q379)
   let q383 := Oom.dot (Int.ofNat 4) q90 Oom.dotZ
   let q384 := Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) Oom.dotU q383
   let q385 := Oom.dot (Int.ofNat 4) q90 q41
   let q386 := Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) Oom.dotU q385
   let q387 := Oom.dot (Int.ofNat 109) q90 q41
   let q388 := Oom.dot (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) Oom.dotU q387
   have q395 := Oom.fuse_nil (Int.ofNat 140) (Int.ofNat 4) (Int.ofNat 4)
   have q396 := Oom.fuse_right _ _ _ _ _ _ q395 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q397 := Oom.fuse_cancel _ _ _ _ _ _ q396 q90 (Int.ofNat 4) (Int.negSucc 139) rfl
   have q398 := Oom.fuse_both _ _ _ _ _ _ q397 Oom.dotU (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     (Int.ofNat 0) (Int.negSucc 35000000000000000000000000000000000000000000000000350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034) rfl
   have q400 := Oom.fuse_nil (Int.ofNat 140) (Int.ofNat 4) (Int.ofNat 68)
   have q401 := Oom.fuse_both _ _ _ _ _ _ q400 q37 (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) rfl
   have q402 := Oom.fuse_cancel _ _ _ _ _ _ q401 q90 (Int.ofNat 4) (Int.negSucc 139) rfl
   have q403 := Oom.fuse_both _ _ _ _ _ _ q402 Oom.dotU (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     (Int.ofNat 0) (Int.negSucc 2058823529411764705882352941176470588235294117647079411764705882352941176470588235294117647058823529411764705882352941176470588235294117647058823529411764705882354) rfl
   have q405 := Oom.fuse_nil (Int.ofNat 140) (Int.ofNat 109) (Int.ofNat 1)
   have q406 := Oom.fuse_both _ _ _ _ _ _ q405 q37 (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 30) rfl
   have q407 := Oom.fuse_cancel _ _ _ _ _ _ q406 q90 (Int.ofNat 109) (Int.negSucc 139) rfl
   have q408 := Oom.fuse_both _ _ _ _ _ _ q407 Oom.dotU (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 0)
     (Int.negSucc 1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000139) rfl
   have q412 := fun (q381 : Oom.Miss false q94 → False) (q382 : Oom.Miss false q384 → Oom.Miss false q67 → Oom.Miss false q386 → Oom.Miss true q388 → False) (q389 : Oom.Miss false q39) (q390 : Oom.Miss false q67) (q391 : Oom.Miss false
     (Oom.dot (Int.negSucc 2058823529411764705882352941176470588235294117647079411764705882352941176470588235294117647058823529411764705882352941176470588235294117647058823529411764705882354) Oom.dotU (Oom.dot
     (Int.negSucc 1) q37 Oom.dotZ))) (q392 : Oom.Miss true (Oom.dot (Int.negSucc 1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000139) Oom.dotU (Oom.dot
     (Int.negSucc 30) q37 Oom.dotZ))) => have q410 := (fun (q394 : Oom.Holds false q94) => have q399 := (Oom.fuse_pos _ _ _ _ _ _ q398 rfl rfl rfl false _ q389 q394 :);
     have q404 := (Oom.fuse_pos _ _ _ _ _ _ q403 rfl rfl rfl false _ q391 q394 :); have q409 := (Oom.fuse_pos _ _ _ _ _ _ q408 rfl rfl rfl true _ q392 q394 :); (q382 q399 q390 q404 q409 :) :);
     (Oom.pivot _ _ (fun (q393 : Oom.Miss false q94) => q381 q393) q410 :)
   let q415 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 31) q90 Oom.dotZ)
   let q416 := Oom.dot (Int.ofNat 38) Oom.dotU (Oom.dot (Int.negSucc 14) q90 Oom.dotZ)
   have q423 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 32) (Int.ofNat 32000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q424 := Oom.fuse_cancel _ _ _ _ _ _ q423 q90 (Int.negSucc 31) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q425 := @Eq.refl ℤ (Int.negSucc 32000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q426 := Oom.fuse_both _ _ _ _ _ _ q424 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q425
   have q428 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 28) (Int.ofNat 1)
   have q429 := Oom.fuse_left _ _ _ _ _ _ q428 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q430 := Oom.fuse_cancel _ _ _ _ _ _ q429 q90 (Int.negSucc 27) (Int.ofNat 1) rfl
   have q431 := Oom.fuse_both _ _ _ _ _ _ q430 Oom.dotU (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982)
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000027999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982) rfl
   have q434 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 137) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000136999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982)
   have q435 := Oom.fuse_cancel _ _ _ _ _ _ q434 q90 (Int.negSucc 136) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q436 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000136999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981)
   have q437 := Oom.fuse_both _ _ _ _ _ _ q435 Oom.dotU (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981)
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q436
   have q439 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 15) (Int.ofNat 14999999999999999999999999999999999999999999999999999999999999999999999999999999999999999962)
   have q440 := Oom.fuse_cancel _ _ _ _ _ _ q439 q90 (Int.negSucc 14) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q441 := @Eq.refl ℤ (Int.negSucc 14999999999999999999999999999999999999999999999999999999999999999999999999999999999999999961)
   have q442 := Oom.fuse_both _ _ _ _ _ _ q440 Oom.dotU (Int.ofNat 38) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q441
   have q446 := fun (q413 : Oom.Miss false q92 → False) (q414 : Oom.Miss false q384 → Oom.Miss false q67 → Oom.Miss false q386 → Oom.Miss false q415 → Oom.Miss true (Oom.dot
     (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982) Oom.dotU (Oom.dot
     (Int.negSucc 27) q90 q41)) → Oom.Miss true (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981) Oom.dotU (Oom.dot
     (Int.negSucc 136) q90 Oom.dotZ)) → Oom.Miss true q416 → Oom.Miss true q388 → False) (q417 : Oom.Miss false q384) (q418 : Oom.Miss false q67) (q419 : Oom.Miss false q386) (q420 : Oom.Miss true q388) =>
     have q432 := (Oom.weaken true false (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000027999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982)
     (Int.negSucc 0) q41 rfl q418 :); have q444 := (fun (q422 : Oom.Holds false q92) => have q427 := (Oom.fuse_pos _ _ _ _ _ _ q426 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false
     (Int.negSucc 0) rfl) q422 :); have q433 := (Oom.fuse_pos _ _ _ _ _ _ q431 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q432 q422 :); have q438 := (Oom.fuse_pos _ _ _ _ _ _ q437 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q422 :); have q443 := (Oom.fuse_pos _ _ _ _ _ _ q442 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q422 :); (q414 q417 q418 q419 q427 q433 q438 q443 q420 :) :); (Oom.pivot _ _ (fun (q421 : Oom.Miss false q92) => q413 q421) q444 :)
   let q449 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 31) q273 Oom.dotZ)
   let q450 := Oom.dot (Int.negSucc 27) q273 q41
   let q451 := Oom.dot (Int.negSucc 136) q273 Oom.dotZ
   let q452 := Oom.dot (Int.ofNat 38) Oom.dotU (Oom.dot (Int.negSucc 14) q273 Oom.dotZ)
   have q463 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 32) (Int.ofNat 1)
   have q464 := Oom.fuse_right _ _ _ _ _ _ q463 q90 (Int.negSucc 0) (Int.negSucc 31) rfl
   have q465 := Oom.fuse_cancel _ _ _ _ _ _ q464 q273 (Int.negSucc 31) (Int.ofNat 1) rfl
   have q466 := Oom.fuse_both _ _ _ _ _ _ q465 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q468 := Oom.fuse_right _ _ _ _ _ _ q429 q90 (Int.negSucc 0) (Int.negSucc 27) rfl
   have q469 := Oom.fuse_cancel _ _ _ _ _ _ q468 q273 (Int.negSucc 27) (Int.ofNat 1) rfl
   have q470 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982)
   have q471 := Oom.fuse_both _ _ _ _ _ _ q469 Oom.dotU (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982)
     (Int.ofNat 0) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982) q470
   have q473 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 137) (Int.ofNat 1)
   have q474 := Oom.fuse_right _ _ _ _ _ _ q473 q90 (Int.negSucc 0) (Int.negSucc 136) rfl
   have q475 := Oom.fuse_cancel _ _ _ _ _ _ q474 q273 (Int.negSucc 136) (Int.ofNat 1) rfl
   have q476 := Oom.fuse_both _ _ _ _ _ _ q475 Oom.dotU (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981)
     (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981) rfl
   have q478 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 15) (Int.ofNat 1)
   have q479 := Oom.fuse_right _ _ _ _ _ _ q478 q90 (Int.negSucc 0) (Int.negSucc 14) rfl
   have q480 := Oom.fuse_cancel _ _ _ _ _ _ q479 q273 (Int.negSucc 14) (Int.ofNat 1) rfl
   have q481 := Oom.fuse_both _ _ _ _ _ _ q480 Oom.dotU (Int.ofNat 38) (Int.ofNat 0) (Int.ofNat 38) rfl
   have q485 := fun (q447 : Oom.Miss false q287 → False) (q448 : Oom.Miss false q384 → Oom.Miss false q67 → Oom.Miss false q386 → Oom.Miss false q449 → Oom.Miss true (Oom.dot
     (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982) Oom.dotU q450) → Oom.Miss true (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981) Oom.dotU q451) → Oom.Miss true q452 → Oom.Miss true q388 → False)
     (q453 : Oom.Miss false q384) (q454 : Oom.Miss false q67) (q455 : Oom.Miss false q386) (q456 : Oom.Miss false q415) (q457 : Oom.Miss true (Oom.dot
     (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982) Oom.dotU (Oom.dot (Int.negSucc 27) q90 q41)))
     (q458 : Oom.Miss true (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981) Oom.dotU (Oom.dot
     (Int.negSucc 136) q90 Oom.dotZ))) (q459 : Oom.Miss true q416) (q460 : Oom.Miss true q388) => have q483 := (fun (q462 : Oom.Holds false q287) => have q467 := (Oom.fuse_pos _ _ _ _ _ _ q466 rfl rfl rfl false _ q456 q462 :);
     have q472 := (Oom.fuse_pos _ _ _ _ _ _ q471 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q457 q462 :); have q477 := (Oom.fuse_pos _ _ _ _ _ _ q476 rfl rfl rfl true _ q458 q462 :);
     have q482 := (Oom.fuse_pos _ _ _ _ _ _ q481 rfl rfl rfl true _ q459 q462 :); (q448 q453 q454 q455 q467 q472 q477 q482 q460 :) :); (Oom.pivot _ _ (fun (q461 : Oom.Miss false q287) => q447 q461) q483 :)
   have q498 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000) (Int.ofNat 1)
   have q499 := Oom.fuse_left _ _ _ _ _ _ q498 q90 (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q500 := Oom.fuse_cancel _ _ _ _ _ _ q499 q107 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q501 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q502 := Oom.fuse_both _ _ _ _ _ _ q500 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q501
   have q504 := Oom.fuse_left _ _ _ _ _ _ q498 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q505 := Oom.fuse_left _ _ _ _ _ _ q504 q90 (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q506 := Oom.fuse_cancel _ _ _ _ _ _ q505 q107 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q507 := Oom.fuse_both _ _ _ _ _ _ q506 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q501
   have q509 := Oom.fuse_left _ _ _ _ _ _ q504 q273 (Int.negSucc 27) (Int.negSucc 27) rfl
   have q510 := Oom.fuse_cancel _ _ _ _ _ _ q509 q107 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q511 := Oom.fuse_both _ _ _ _ _ _ q510 Oom.dotU (Int.ofNat 17) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982) q470
   have q513 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q514 := Oom.fuse_left _ _ _ _ _ _ q513 q273 (Int.negSucc 136) (Int.negSucc 136) (@Eq.refl ℤ (Int.negSucc 136))
   have q515 := Oom.fuse_cancel _ _ _ _ _ _ q514 q107 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q516 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981)
   have q517 := Oom.fuse_both _ _ _ _ _ _ q515 Oom.dotU (Int.ofNat 18) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981) q516
   have q519 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 1)
   have q520 := Oom.fuse_left _ _ _ _ _ _ q519 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q521 := Oom.fuse_left _ _ _ _ _ _ q520 q90 (Int.ofNat 109) (Int.ofNat 109) rfl
   have q522 := Oom.fuse_cancel _ _ _ _ _ _ q521 q107 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) rfl
   have q523 := Oom.fuse_both _ _ _ _ _ _ q522 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
   have q527 := fun (q486 : Oom.Miss false q108 → False) (q487 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) q107 q383)) → Oom.Miss false q67 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) q107 q385)) → Oom.Miss false q449 → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot
     (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) q107 q450)) → Oom.Miss true (Oom.dot (Int.ofNat 18) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q107 q451)) → Oom.Miss true q452 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 9999999999999999999999) q107 q387)) → False) (q488 : Oom.Miss false q384) (q489 : Oom.Miss false q67) (q490 : Oom.Miss false q386) (q491 : Oom.Miss false q449) (q492 : Oom.Miss true (Oom.dot
     (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999982) Oom.dotU q450)) (q493 : Oom.Miss true (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981) Oom.dotU q451)) (q494 : Oom.Miss true q452)
     (q495 : Oom.Miss true q388) => have q525 := (fun (q497 : Oom.Holds false q108) => have q503 := (Oom.fuse_pos _ _ _ _ _ _ q502 rfl rfl rfl false _ q488 q497 :);
     have q508 := (Oom.fuse_pos _ _ _ _ _ _ q507 rfl rfl rfl false _ q490 q497 :); have q512 := (Oom.fuse_pos _ _ _ _ _ _ q511 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q492 q497 :);
     have q518 := (Oom.fuse_pos _ _ _ _ _ _ q517 rfl rfl rfl true _ q493 q497 :); have q524 := (Oom.fuse_pos _ _ _ _ _ _ q523 rfl rfl rfl true _ q495 q497 :); (q487 q503 q489 q508 q491 q512 q518 q494 q524 :) :);
     (Oom.pivot _ _ (fun (q496 : Oom.Miss false q108) => q486 q496) q525 :)
   let q529 := Oom.V c.dp
   let q530 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q529 (Oom.dot (Int.negSucc 999999999999999999) q107 Oom.dotZ))
   let q532 := Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000009999) q529 q450)
   let q533 := Oom.dot (Int.ofNat 18) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999) q529 q451)
   have q544 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000) (Int.ofNat 1)
   have q545 := Oom.fuse_left _ _ _ _ _ _ q544 q90 (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q546 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999)
   have q547 := Oom.fuse_right _ _ _ _ _ _ q545 q107 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) q546
   have q548 := Oom.fuse_cancel _ _ _ _ _ _ q547 q529 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q549 := Oom.fuse_both _ _ _ _ _ _ q548 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q551 := Oom.fuse_left _ _ _ _ _ _ q544 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q552 := Oom.fuse_left _ _ _ _ _ _ q551 q90 (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q553 := Oom.fuse_right _ _ _ _ _ _ q552 q107 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) q546
   have q554 := Oom.fuse_cancel _ _ _ _ _ _ q553 q529 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q555 := Oom.fuse_both _ _ _ _ _ _ q554 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q557 := Oom.fuse_left _ _ _ _ _ _ q551 q273 (Int.negSucc 27) (Int.negSucc 27) rfl
   have q558 := Oom.fuse_right _ _ _ _ _ _ q557 q107 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) q546
   have q559 := Oom.fuse_cancel _ _ _ _ _ _ q558 q529 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q560 := Oom.fuse_both _ _ _ _ _ _ q559 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
   have q562 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q563 := Oom.fuse_left _ _ _ _ _ _ q562 q273 (Int.negSucc 136) (Int.negSucc 136) (@Eq.refl ℤ (Int.negSucc 136))
   have q564 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
   have q565 := Oom.fuse_right _ _ _ _ _ _ q563 q107 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q564
   have q566 := Oom.fuse_cancel _ _ _ _ _ _ q565 q529 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q567 := Oom.fuse_both _ _ _ _ _ _ q566 Oom.dotU (Int.ofNat 18) (Int.ofNat 0) (Int.ofNat 18) rfl
   have q569 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
   have q570 := Oom.fuse_left _ _ _ _ _ _ q569 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q571 := Oom.fuse_left _ _ _ _ _ _ q570 q90 (Int.ofNat 109) (Int.ofNat 109) rfl
   have q572 := Oom.fuse_right _ _ _ _ _ _ q571 q107 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
   have q573 := Oom.fuse_cancel _ _ _ _ _ _ q572 q529 (Int.negSucc 9999) (Int.ofNat 1) rfl
   have q574 := Oom.fuse_both _ _ _ _ _ _ q573 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q578 := fun (q528 : Oom.Miss false q530 → False) (q531 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 1000000000000000000000000000000000000000000000000009999) q529 q383)) → Oom.Miss false q67 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 1000000000000000000000000000000000000000000000000009999) q529 q385)) → Oom.Miss false q449 → Oom.Miss true q532 → Oom.Miss true q533 → Oom.Miss true q452 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 9999) q529 q387)) → False) (q534 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) q107 q383))) (q535 : Oom.Miss false q67)
     (q536 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) q107 q385))) (q537 : Oom.Miss false q449) (q538 : Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) q107 q450))) (q539 : Oom.Miss true (Oom.dot (Int.ofNat 18) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q107 q451))) (q540 : Oom.Miss true q452) (q541 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 9999999999999999999999) q107 q387))) => have q576 := (fun (q543 : Oom.Holds false q530) => have q550 := (Oom.fuse_pos _ _ _ _ _ _ q549 rfl rfl rfl false _ q534 q543 :);
     have q556 := (Oom.fuse_pos _ _ _ _ _ _ q555 rfl rfl rfl false _ q536 q543 :); have q561 := (Oom.fuse_pos _ _ _ _ _ _ q560 rfl rfl rfl true _ q538 q543 :); have q568 := (Oom.fuse_pos _ _ _ _ _ _ q567 rfl rfl rfl true _ q539 q543 :);
     have q575 := (Oom.fuse_pos _ _ _ _ _ _ q574 rfl rfl rfl true _ q541 q543 :); (q531 q550 q535 q556 q537 q561 q568 q540 q575 :) :); (Oom.pivot _ _ (fun (q542 : Oom.Miss false q530) => q528 q542) q576 :)
   have q581 := fun (q579 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q529 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.S)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q529 _ _ rfl) q579)
   have q582 := Oom.fuse_right _ _ _ _ _ _ q125 q107 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q583 := Oom.fuse_left _ _ _ _ _ _ q582 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q584 := Oom.fuse_cancel _ _ _ _ _ _ q583 q529 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q585 := Oom.fuse_both _ _ _ _ _ _ q584 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q586 := Oom.fuse_cancel _ _ _ _ _ _ q113 q107 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q587 := Oom.fuse_cancel _ _ _ _ _ _ q586 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q588 := Oom.fuse_both _ _ _ _ _ _ q587 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q589 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.S)) (Oom.dot (Int.negSucc 999999999999999999) q107 Oom.dotZ)))
     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
   have q590 := Oom.fuse_pos _ _ _ _ _ _ q588 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q589
   have q591 := Oom.fuse_neg _ _ _ _ _ _ q585 rfl rfl rfl false false q590
   let q594 := Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000009999) q529 Oom.dotZ
   let q595 := Oom.dot (Int.ofNat 4) q220 q594
   let q596 := Oom.dot (Int.negSucc 0) Oom.dotU q595
   let q597 := Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000009999) q529 q41
   let q598 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 4) q220 q597)
   let q599 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 109) q220 (Oom.dot (Int.negSucc 9999) q529 q41))
   have q610 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 1)
   have q611 := Oom.fuse_right _ _ _ _ _ _ q610 q90 (Int.ofNat 1) (Int.ofNat 4) rfl
   have q612 := Oom.fuse_left _ _ _ _ _ _ q611 q529 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
   have q613 := Oom.fuse_cancel _ _ _ _ _ _ q612 q220 (Int.ofNat 4) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q614 := Oom.fuse_both _ _ _ _ _ _ q613 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q616 := Oom.fuse_left _ _ _ _ _ _ q610 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q617 := Oom.fuse_right _ _ _ _ _ _ q616 q90 (Int.ofNat 1) (Int.ofNat 4) rfl
   have q618 := Oom.fuse_left _ _ _ _ _ _ q617 q529 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
   have q619 := Oom.fuse_cancel _ _ _ _ _ _ q618 q220 (Int.ofNat 4) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q620 := Oom.fuse_both _ _ _ _ _ _ q619 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q622 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 109) (Int.ofNat 1)
   have q623 := Oom.fuse_left _ _ _ _ _ _ q622 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q624 := Oom.fuse_right _ _ _ _ _ _ q623 q90 (Int.ofNat 1) (Int.ofNat 109) rfl
   have q625 := Oom.fuse_left _ _ _ _ _ _ q624 q529 (Int.negSucc 9999) (Int.negSucc 9999) rfl
   have q626 := Oom.fuse_cancel _ _ _ _ _ _ q625 q220 (Int.ofNat 109) (Int.negSucc 0) rfl
   have q627 := Oom.fuse_both _ _ _ _ _ _ q626 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q631 := fun (q592 : Oom.Miss false q223 → False)
     (q593 : Oom.Miss false q596 → Oom.Miss false q67 → Oom.Miss false q598 → Oom.Miss false q449 → Oom.Miss true q532 → Oom.Miss true q533 → Oom.Miss true q452 → Oom.Miss true q599 → False) (q600 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000009999) q529 q383))) (q601 : Oom.Miss false q67) (q602 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 1000000000000000000000000000000000000000000000000009999) q529 q385))) (q603 : Oom.Miss false q449) (q604 : Oom.Miss true q532) (q605 : Oom.Miss true q533) (q606 : Oom.Miss true q452) (q607 : Oom.Miss true (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 9999) q529 q387))) => have q629 := (fun (q609 : Oom.Holds false q223) => have q615 := (Oom.fuse_pos _ _ _ _ _ _ q614 rfl rfl rfl false _ q600 q609 :);
     have q621 := (Oom.fuse_pos _ _ _ _ _ _ q620 rfl rfl rfl false _ q602 q609 :); have q628 := (Oom.fuse_pos _ _ _ _ _ _ q627 rfl rfl rfl true _ q607 q609 :); (q593 q615 q601 q621 q603 q604 q605 q606 q628 :) :);
     (Oom.pivot _ _ (fun (q608 : Oom.Miss false q223) => q592 q608) q629 :)
   let q634 := Oom.dot (Int.negSucc 31) q220 Oom.dotZ
   let q635 := Oom.dot (Int.negSucc 0) Oom.dotU q634
   let q636 := Oom.dot (Int.ofNat 18) Oom.dotU (Oom.dot (Int.negSucc 136) q220 (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999) q529 Oom.dotZ))
   let q637 := Oom.dot (Int.ofNat 38) Oom.dotU (Oom.dot (Int.negSucc 14) q220 Oom.dotZ)
   have q648 := Oom.fuse_right _ _ _ _ _ _ q463 q273 (Int.negSucc 0) (Int.negSucc 31) rfl
   have q649 := Oom.fuse_cancel _ _ _ _ _ _ q648 q220 (Int.negSucc 31) (Int.ofNat 1) rfl
   have q650 := Oom.fuse_both _ _ _ _ _ _ q649 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q652 := Oom.fuse_right _ _ _ _ _ _ q429 q273 (Int.negSucc 0) (Int.negSucc 27) rfl
   have q653 := Oom.fuse_left _ _ _ _ _ _ q652 q529 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
   have q654 := Oom.fuse_cancel _ _ _ _ _ _ q653 q220 (Int.negSucc 27) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q655 := Oom.fuse_both _ _ _ _ _ _ q654 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
   have q657 := Oom.fuse_right _ _ _ _ _ _ q473 q273 (Int.negSucc 0) (Int.negSucc 136) rfl
   have q658 := Oom.fuse_left _ _ _ _ _ _ q657 q529 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
   have q659 := Oom.fuse_cancel _ _ _ _ _ _ q658 q220 (Int.negSucc 136) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q660 := Oom.fuse_both _ _ _ _ _ _ q659 Oom.dotU (Int.ofNat 18) (Int.ofNat 0) (Int.ofNat 18) (@Eq.refl ℤ (Int.ofNat 18))
   have q662 := Oom.fuse_right _ _ _ _ _ _ q478 q273 (Int.negSucc 0) (Int.negSucc 14) rfl
   have q663 := Oom.fuse_cancel _ _ _ _ _ _ q662 q220 (Int.negSucc 14) (Int.ofNat 1) rfl
   have q664 := Oom.fuse_both _ _ _ _ _ _ q663 Oom.dotU (Int.ofNat 38) (Int.ofNat 0) (Int.ofNat 38) (@Eq.refl ℤ (Int.ofNat 38))
   have q668 := fun (q632 : Oom.Miss false q302 → False) (q633 : Oom.Miss false q596 → Oom.Miss false q67 → Oom.Miss false q598 → Oom.Miss false q635 → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot
     (Int.negSucc 27) q220 q597)) → Oom.Miss true q636 → Oom.Miss true q637 → Oom.Miss true q599 → False) (q638 : Oom.Miss false q596) (q639 : Oom.Miss false q67) (q640 : Oom.Miss false q598) (q641 : Oom.Miss false q449)
     (q642 : Oom.Miss true q532) (q643 : Oom.Miss true q533) (q644 : Oom.Miss true q452) (q645 : Oom.Miss true q599) => have q666 := (fun (q647 : Oom.Holds false q302) => have q651 := (Oom.fuse_pos _ _ _ _ _ _ q650 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q641 q647 :); have q656 := (Oom.fuse_pos _ _ _ _ _ _ q655 rfl rfl rfl true _ q642 q647 :); have q661 := (Oom.fuse_pos _ _ _ _ _ _ q660 rfl rfl rfl true _ q643 q647 :);
     have q665 := (Oom.fuse_pos _ _ _ _ _ _ q664 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q644 q647 :); (q633 q638 q639 q640 q651 q656 q661 q665 q645 :) :);
     (Oom.pivot _ _ (fun (q646 : Oom.Miss false q302) => q632 q646) q666 :)
   let q670 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q350 q41)
   let q672 := Oom.dot (Int.negSucc 0) q350 Oom.dotZ
   let q673 := Oom.dot (Int.negSucc 0) Oom.dotU q672
   let q674 := Oom.dot (Int.negSucc 0) q350 q595
   let q675 := Oom.dot (Int.negSucc 0) q350 (Oom.dot (Int.negSucc 27) q220 q594)
   let q676 := Oom.dot (Int.negSucc 9999) q529 Oom.dotZ
   let q677 := Oom.dot (Int.negSucc 0) q350 (Oom.dot (Int.ofNat 109) q220 q676)
   have q688 := Oom.fuse_right _ _ _ _ _ _ q113 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q689 := Oom.fuse_cancel _ _ _ _ _ _ q688 q350 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q690 := Oom.fuse_both _ _ _ _ _ _ q689 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q692 := Oom.fuse_left _ _ _ _ _ _ q688 q529 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
   have q693 := Oom.fuse_left _ _ _ _ _ _ q692 q220 (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q694 := Oom.fuse_cancel _ _ _ _ _ _ q693 q350 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q695 := Oom.fuse_both _ _ _ _ _ _ q694 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q697 := Oom.fuse_left _ _ _ _ _ _ q692 q220 (Int.negSucc 27) (Int.negSucc 27) rfl
   have q698 := Oom.fuse_cancel _ _ _ _ _ _ q697 q350 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q699 := Oom.fuse_both _ _ _ _ _ _ q698 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
   have q701 := Oom.fuse_left _ _ _ _ _ _ q688 q529 (Int.negSucc 9999) (Int.negSucc 9999) rfl
   have q702 := Oom.fuse_left _ _ _ _ _ _ q701 q220 (Int.ofNat 109) (Int.ofNat 109) rfl
   have q703 := Oom.fuse_cancel _ _ _ _ _ _ q702 q350 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q704 := Oom.fuse_both _ _ _ _ _ _ q703 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q708 := fun (q669 : Oom.Miss false q670 → False) (q671 : Oom.Miss false q596 → Oom.Miss false q673 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q674) → Oom.Miss false q635 → Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q675) → Oom.Miss true q636 → Oom.Miss true q637 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU q677) → False) (q678 : Oom.Miss false q596) (q679 : Oom.Miss false q67) (q680 : Oom.Miss false q598)
     (q681 : Oom.Miss false q635) (q682 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 27) q220 q597))) (q683 : Oom.Miss true q636) (q684 : Oom.Miss true q637) (q685 : Oom.Miss true q599) => have q706 := (fun
     (q687 : Oom.Holds false q670) => have q691 := (Oom.fuse_pos _ _ _ _ _ _ q690 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q679 q687 :);
     have q696 := (Oom.fuse_pos _ _ _ _ _ _ q695 rfl rfl rfl false _ q680 q687 :); have q700 := (Oom.fuse_pos _ _ _ _ _ _ q699 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q682 q687 :);
     have q705 := (Oom.fuse_pos _ _ _ _ _ _ q704 rfl rfl rfl true _ q685 q687 :); (q671 q678 q691 q696 q681 q700 q683 q684 q705 :) :); (Oom.pivot _ _ (fun (q686 : Oom.Miss false q670) => q669 q686) q706 :)
   have q710 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Level.G_pow c l))
   have q712 := fun (q709 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q350 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ l.GBits)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ q710 (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ _ q350 _ _ rfl) q709)
   have q713 := Oom.fuse_right _ _ _ _ _ _ q125 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q714 := Oom.fuse_left _ _ _ _ _ _ q713 (Oom.L (2 ^ l.GBits) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q715 := Oom.fuse_cancel _ _ _ _ _ _ q714 q350 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q716 := Oom.fuse_both _ _ _ _ _ _ q715 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q717 := Oom.fuse_cancel _ _ _ _ _ _ q113 q37 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q718 := Oom.fuse_cancel _ _ _ _ _ _ q717 (Oom.L (2 ^ l.GBits) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q719 := Oom.fuse_both _ _ _ _ _ _ q718 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q720 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ l.GBits :))
   have q721 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ l.GBits)) q41) :) q720
   have q722 := Oom.fuse_pos _ _ _ _ _ _ q719 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q721
   have q723 := Oom.fuse_neg _ _ _ _ _ _ q716 rfl rfl rfl false false q722
   let q725 := Oom.V l.tBits
   let q726 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q725 Oom.dotZ)
   let q728 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q725 Oom.dotZ)
   let q729 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q725 q677)
   have q740 := Oom.fuse_cancel _ _ _ _ _ _ q113 q725 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q741 := Oom.fuse_both _ _ _ _ _ _ q740 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q743 := Oom.fuse_left _ _ _ _ _ _ q113 q529 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
   have q744 := Oom.fuse_left _ _ _ _ _ _ q743 q220 (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q745 := Oom.fuse_cancel _ _ _ _ _ _ q744 q725 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q746 := Oom.fuse_both _ _ _ _ _ _ q745 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q748 := Oom.fuse_left _ _ _ _ _ _ q744 q350 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q749 := Oom.fuse_cancel _ _ _ _ _ _ q748 q725 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q750 := Oom.fuse_both _ _ _ _ _ _ q749 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q752 := Oom.fuse_left _ _ _ _ _ _ q743 q220 (Int.negSucc 27) (Int.negSucc 27) rfl
   have q753 := Oom.fuse_left _ _ _ _ _ _ q752 q350 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q754 := Oom.fuse_cancel _ _ _ _ _ _ q753 q725 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q755 := Oom.fuse_both _ _ _ _ _ _ q754 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q757 := Oom.fuse_left _ _ _ _ _ _ q113 q529 (Int.negSucc 9999) (Int.negSucc 9999) rfl
   have q758 := Oom.fuse_left _ _ _ _ _ _ q757 q220 (Int.ofNat 109) (Int.ofNat 109) rfl
   have q759 := Oom.fuse_left _ _ _ _ _ _ q758 q350 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q760 := Oom.fuse_cancel _ _ _ _ _ _ q759 q725 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q761 := Oom.fuse_both _ _ _ _ _ _ q760 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q766 := fun (q724 : Oom.Miss false q726 → False) (q727 : Oom.Miss false q728 → Oom.Miss false q596 → Oom.Miss false q673 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q725 q595)) → Oom.Miss false
     (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q725 q674)) → Oom.Miss false q635 → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot
     (Int.negSucc 0) q725 q675)) → Oom.Miss true q636 → Oom.Miss true q637 → Oom.Miss true q729 → False) (q730 : Oom.Miss false q596) (q731 : Oom.Miss false q673) (q732 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q674))
     (q733 : Oom.Miss false q635) (q734 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q675)) (q735 : Oom.Miss true q636) (q736 : Oom.Miss true q637) (q737 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU q677)) => have q764 := (fun
     (q739 : Oom.Holds false q726) => have q742 := (Oom.fuse_pos _ _ _ _ _ _ q741 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q739 :); have q747 := (Oom.fuse_pos _ _ _ _ _ _ q746 rfl rfl rfl false _ q730 q739 :);
     have q751 := (Oom.fuse_pos _ _ _ _ _ _ q750 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q732 q739 :); have q756 := (Oom.fuse_pos _ _ _ _ _ _ q755 rfl rfl rfl true _ q734 q739 :);
     have q762 := (Oom.fuse_pos _ _ _ _ _ _ q761 rfl rfl rfl true _ q737 q739 :); (q727 q742 q730 q731 q747 q751 q733 q756 q735 q736 q762 :) :); (Oom.pivot _ _ (fun (q738 : Oom.Miss false q726) => q724 q738) q764 :)
   let q768 := Oom.V c.dT
   let q769 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q768 (Oom.dot (Int.negSucc 999999999999999999999999999999999999) q529 Oom.dotZ))
   let q771 := Oom.dot (Int.ofNat 4) q220 q676
   let q772 := Oom.dot (Int.negSucc 999999999999999999) q768 q771
   let q773 := Oom.dot (Int.negSucc 0) Oom.dotU q772
   let q774 := Oom.dot (Int.negSucc 0) q350 q771
   let q775 := Oom.dot (Int.negSucc 0) q350 (Oom.dot (Int.negSucc 27) q220 q676)
   let q776 := Oom.dot (Int.negSucc 136) q220 Oom.dotZ
   let q777 := Oom.dot (Int.ofNat 18) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999) q768 q776)
   have q790 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
   have q791 := Oom.fuse_both _ _ _ _ _ _ q790 q529 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
   have q792 := Oom.fuse_left _ _ _ _ _ _ q791 q220 (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q793 := Oom.fuse_cancel _ _ _ _ _ _ q792 q768 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q794 := Oom.fuse_both _ _ _ _ _ _ q793 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q796 := Oom.fuse_left _ _ _ _ _ _ q792 q725 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q797 := Oom.fuse_cancel _ _ _ _ _ _ q796 q768 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q798 := Oom.fuse_both _ _ _ _ _ _ q797 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q800 := Oom.fuse_left _ _ _ _ _ _ q792 q350 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q801 := Oom.fuse_left _ _ _ _ _ _ q800 q725 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q802 := Oom.fuse_cancel _ _ _ _ _ _ q801 q768 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q803 := Oom.fuse_both _ _ _ _ _ _ q802 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q805 := Oom.fuse_left _ _ _ _ _ _ q791 q220 (Int.negSucc 27) (Int.negSucc 27) rfl
   have q806 := Oom.fuse_left _ _ _ _ _ _ q805 q350 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q807 := Oom.fuse_left _ _ _ _ _ _ q806 q725 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q808 := Oom.fuse_cancel _ _ _ _ _ _ q807 q768 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q809 := Oom.fuse_both _ _ _ _ _ _ q808 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q811 := Oom.fuse_right _ _ _ _ _ _ q790 q529 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
   have q812 := Oom.fuse_left _ _ _ _ _ _ q811 q220 (Int.negSucc 136) (Int.negSucc 136) (@Eq.refl ℤ (Int.negSucc 136))
   have q813 := Oom.fuse_cancel _ _ _ _ _ _ q812 q768 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q814 := Oom.fuse_both _ _ _ _ _ _ q813 Oom.dotU (Int.ofNat 18) (Int.ofNat 0) (Int.ofNat 18) (@Eq.refl ℤ (Int.ofNat 18))
   have q819 := fun (q767 : Oom.Miss false q769 → False) (q770 : Oom.Miss false q728 → Oom.Miss false q773 → Oom.Miss false q673 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999) q768 (Oom.dot
     (Int.negSucc 0) q725 q771))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999) q768 (Oom.dot (Int.negSucc 0) q725 q774))) → Oom.Miss false q635 → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU
     (Oom.dot (Int.negSucc 999999999999999999) q768 (Oom.dot (Int.negSucc 0) q725 q775))) → Oom.Miss true q777 → Oom.Miss true q637 → Oom.Miss true q729 → False) (q778 : Oom.Miss false q728) (q779 : Oom.Miss false q596)
     (q780 : Oom.Miss false q673) (q781 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q725 q595))) (q782 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q725 q674)))
     (q783 : Oom.Miss false q635) (q784 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) q725 q675))) (q785 : Oom.Miss true q636) (q786 : Oom.Miss true q637) (q787 : Oom.Miss true q729) => have q817 := (fun
     (q789 : Oom.Holds false q769) => have q795 := (Oom.fuse_pos _ _ _ _ _ _ q794 rfl rfl rfl false _ q779 q789 :); have q799 := (Oom.fuse_pos _ _ _ _ _ _ q798 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q781 q789 :); have q804 := (Oom.fuse_pos _ _ _ _ _ _ q803 rfl rfl rfl false _ q782 q789 :); have q810 := (Oom.fuse_pos _ _ _ _ _ _ q809 rfl rfl rfl true _ q784 q789 :);
     have q815 := (Oom.fuse_pos _ _ _ _ _ _ q814 rfl rfl rfl true _ q785 q789 :); (q770 q778 q795 q780 q799 q804 q783 q810 q815 q786 q787 :) :); (Oom.pivot _ _ (fun (q788 : Oom.Miss false q769) => q767 q788) q817 :)
   let q821 := Oom.V (shield 1000000000000000000 * c.dJ)
   have q823 := fun (q820 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q768 (Oom.dot (Int.negSucc 0) q821 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q821 q768 _ _ rfl) q820)
   have q824 := Oom.fuse_right _ _ _ _ _ _ q125 q529 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
   have q825 := Oom.fuse_left _ _ _ _ _ _ q824 q821 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q826 := Oom.fuse_cancel _ _ _ _ _ _ q825 q768 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q827 := Oom.fuse_both _ _ _ _ _ _ q826 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q828 := Oom.fuse_right _ _ _ _ _ _ q130 q529 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q829 := Oom.fuse_left _ _ _ _ _ _ q828 (Oom.V c.dJ) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q830 := Oom.fuse_cancel _ _ _ _ _ _ q829 q821 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q831 := Oom.fuse_both _ _ _ _ _ _ q830 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q834 := fun (q832 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q832)
   have q835 := Oom.fuse_right _ _ _ _ _ _ q125 q529 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q836 := Oom.fuse_left _ _ _ _ _ _ q835 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q837 := Oom.fuse_cancel _ _ _ _ _ _ q836 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q838 := Oom.fuse_both _ _ _ _ _ _ q837 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q839 := Oom.fuse_cancel _ _ _ _ _ _ q113 q529 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q840 := Oom.fuse_cancel _ _ _ _ _ _ q839 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q841 := Oom.fuse_both _ _ _ _ _ _ q840 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q842 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot (Int.negSucc 999999999999999999) q529 Oom.dotZ)))
     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
   have q843 := Oom.fuse_pos _ _ _ _ _ _ q841 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q842
   have q844 := Oom.fuse_neg _ _ _ _ _ _ q838 rfl rfl rfl false false q843
   have q845 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q834 q844)
   have q846 := Oom.fuse_cancel _ _ _ _ _ _ q839 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q847 := Oom.fuse_both _ _ _ _ _ _ q846 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q848 := Oom.fuse_pos _ _ _ _ _ _ q847 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q845
   have q849 := Oom.fuse_neg _ _ _ _ _ _ q831 rfl rfl rfl false false q848
   have q850 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q821 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dJ) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000)) q849
   have q851 := Oom.fuse_cancel _ _ _ _ _ _ q113 q529 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
   have q852 := Oom.fuse_cancel _ _ _ _ _ _ q851 q821 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q853 := Oom.fuse_both _ _ _ _ _ _ q852 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q854 := Oom.fuse_pos _ _ _ _ _ _ q853 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q850)
   have q855 := Oom.fuse_neg _ _ _ _ _ _ q827 rfl rfl rfl false false q854
   let q857 := Oom.L l.t
   let q858 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q857 (Oom.dot (Int.negSucc 0) q725 Oom.dotZ))
   let q860 := Oom.dot (Int.negSucc 0) q857 Oom.dotZ
   let q861 := Oom.dot (Int.negSucc 0) Oom.dotU q860
   let q862 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q857 q772)
   let q863 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q857 (Oom.dot (Int.negSucc 999999999999999999) q768 q774))
   let q864 := Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) q857 (Oom.dot (Int.negSucc 999999999999999999) q768 q775))
   let q865 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q857 q677)
   have q878 := Oom.fuse_right _ _ _ _ _ _ q113 q725 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q879 := Oom.fuse_cancel _ _ _ _ _ _ q878 q857 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q880 := Oom.fuse_both _ _ _ _ _ _ q879 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q882 := Oom.fuse_left _ _ _ _ _ _ q757 q220 (Int.ofNat 4) (Int.ofNat 4) rfl
   have q883 := Oom.fuse_right _ _ _ _ _ _ q882 q725 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q884 := Oom.fuse_left _ _ _ _ _ _ q883 q768 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
   have q885 := Oom.fuse_cancel _ _ _ _ _ _ q884 q857 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q886 := Oom.fuse_both _ _ _ _ _ _ q885 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q888 := Oom.fuse_left _ _ _ _ _ _ q882 q350 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q889 := Oom.fuse_right _ _ _ _ _ _ q888 q725 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q890 := Oom.fuse_left _ _ _ _ _ _ q889 q768 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
   have q891 := Oom.fuse_cancel _ _ _ _ _ _ q890 q857 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q892 := Oom.fuse_both _ _ _ _ _ _ q891 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q894 := Oom.fuse_left _ _ _ _ _ _ q757 q220 (Int.negSucc 27) (Int.negSucc 27) rfl
   have q895 := Oom.fuse_left _ _ _ _ _ _ q894 q350 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q896 := Oom.fuse_right _ _ _ _ _ _ q895 q725 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q897 := Oom.fuse_left _ _ _ _ _ _ q896 q768 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
   have q898 := Oom.fuse_cancel _ _ _ _ _ _ q897 q857 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q899 := Oom.fuse_both _ _ _ _ _ _ q898 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q901 := Oom.fuse_right _ _ _ _ _ _ q759 q725 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q902 := Oom.fuse_cancel _ _ _ _ _ _ q901 q857 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q903 := Oom.fuse_both _ _ _ _ _ _ q902 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q908 := fun (q856 : Oom.Miss false q858 → False)
     (q859 : Oom.Miss false q861 → Oom.Miss false q773 → Oom.Miss false q673 → Oom.Miss false q862 → Oom.Miss false q863 → Oom.Miss false q635 → Oom.Miss true q864 → Oom.Miss true q777 → Oom.Miss true q637 → Oom.Miss true q865 → False)
     (q866 : Oom.Miss false q728) (q867 : Oom.Miss false q773) (q868 : Oom.Miss false q673) (q869 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999) q768 (Oom.dot (Int.negSucc 0) q725 q771))))
     (q870 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999) q768 (Oom.dot (Int.negSucc 0) q725 q774)))) (q871 : Oom.Miss false q635) (q872 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999) q768 (Oom.dot (Int.negSucc 0) q725 q775)))) (q873 : Oom.Miss true q777) (q874 : Oom.Miss true q637) (q875 : Oom.Miss true q729) => have q906 := (fun (q877 : Oom.Holds false q858) =>
     have q881 := (Oom.fuse_pos _ _ _ _ _ _ q880 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q866 q877 :); have q887 := (Oom.fuse_pos _ _ _ _ _ _ q886 rfl rfl rfl false _ q869 q877 :);
     have q893 := (Oom.fuse_pos _ _ _ _ _ _ q892 rfl rfl rfl false _ q870 q877 :); have q900 := (Oom.fuse_pos _ _ _ _ _ _ q899 rfl rfl rfl true _ q872 q877 :); have q904 := (Oom.fuse_pos _ _ _ _ _ _ q903 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q875 q877 :); (q859 q881 q867 q868 q887 q893 q871 q900 q873 q874 q904 :) :); (Oom.pivot _ _ (fun (q876 : Oom.Miss false q858) => q856 q876) q906 :)
   have q910 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Level.t_pow c l))
   have q912 := fun (q909 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q857 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ l.tBits)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ q910 (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ _ q857 _ _ rfl) q909)
   have q913 := Oom.fuse_right _ _ _ _ _ _ q125 q725 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q914 := Oom.fuse_left _ _ _ _ _ _ q913 (Oom.L (2 ^ l.tBits) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q915 := Oom.fuse_cancel _ _ _ _ _ _ q914 q857 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q916 := Oom.fuse_both _ _ _ _ _ _ q915 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q917 := Oom.fuse_cancel _ _ _ _ _ _ q113 q725 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q918 := Oom.fuse_cancel _ _ _ _ _ _ q917 (Oom.L (2 ^ l.tBits) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q919 := Oom.fuse_both _ _ _ _ _ _ q918 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q920 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ l.tBits :))
   have q921 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ l.tBits)) (Oom.dot (Int.negSucc 0) q725 Oom.dotZ)) :) q920
   have q922 := Oom.fuse_pos _ _ _ _ _ _ q919 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q921
   have q923 := Oom.fuse_neg _ _ _ _ _ _ q916 rfl rfl rfl false false q922
   let q925 := Oom.V (shield 1000000000000000000 * c.dT)
   let q926 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q925 (Oom.dot (Int.negSucc 999999999999999999) q768 Oom.dotZ))
   let q928 := Oom.dot (Int.ofNat 18) Oom.dotU (Oom.dot (Int.negSucc 0) q925 q776)
   have q941 := Oom.fuse_left _ _ _ _ _ _ q113 q220 (Int.negSucc 136) (Int.negSucc 136) rfl
   have q942 := Oom.fuse_right _ _ _ _ _ _ q941 q768 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
   have q943 := Oom.fuse_cancel _ _ _ _ _ _ q942 q925 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q944 := Oom.fuse_both _ _ _ _ _ _ q943 Oom.dotU (Int.ofNat 18) (Int.ofNat 0) (Int.ofNat 18) (@Eq.refl ℤ (Int.ofNat 18))
   have q949 := fun (q924 : Oom.Miss false q926 → False)
     (q927 : Oom.Miss false q861 → Oom.Miss false q773 → Oom.Miss false q673 → Oom.Miss false q862 → Oom.Miss false q863 → Oom.Miss false q635 → Oom.Miss true q864 → Oom.Miss true q928 → Oom.Miss true q637 → Oom.Miss true q865 → False)
     (q929 : Oom.Miss false q861) (q930 : Oom.Miss false q773) (q931 : Oom.Miss false q673) (q932 : Oom.Miss false q862) (q933 : Oom.Miss false q863) (q934 : Oom.Miss false q635) (q935 : Oom.Miss true q864) (q936 : Oom.Miss true q777)
     (q937 : Oom.Miss true q637) (q938 : Oom.Miss true q865) => have q947 := (fun (q940 : Oom.Holds false q926) => have q945 := (Oom.fuse_pos _ _ _ _ _ _ q944 rfl rfl rfl true _ q936 q940 :);
     (q927 q929 q930 q931 q932 q933 q934 q935 q945 q937 q938 :) :); (Oom.pivot _ _ (fun (q939 : Oom.Miss false q926) => q924 q939) q947 :)
   let q951 := Oom.V c.h
   let q952 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q951 (Oom.dot (Int.negSucc 999999999999999999) q768 Oom.dotZ))
   let q954 := Oom.dot (Int.negSucc 0) q951 q771
   have q967 := Oom.fuse_right _ _ _ _ _ _ q882 q768 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
   have q968 := Oom.fuse_cancel _ _ _ _ _ _ q967 q951 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q969 := Oom.fuse_both _ _ _ _ _ _ q968 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q971 := Oom.fuse_left _ _ _ _ _ _ q967 q857 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q972 := Oom.fuse_cancel _ _ _ _ _ _ q971 q951 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q973 := Oom.fuse_both _ _ _ _ _ _ q972 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q975 := Oom.fuse_right _ _ _ _ _ _ q888 q768 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
   have q976 := Oom.fuse_left _ _ _ _ _ _ q975 q857 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q977 := Oom.fuse_cancel _ _ _ _ _ _ q976 q951 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q978 := Oom.fuse_both _ _ _ _ _ _ q977 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q980 := Oom.fuse_right _ _ _ _ _ _ q895 q768 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
   have q981 := Oom.fuse_left _ _ _ _ _ _ q980 q857 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q982 := Oom.fuse_cancel _ _ _ _ _ _ q981 q951 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q983 := Oom.fuse_both _ _ _ _ _ _ q982 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
   have q988 := fun (q950 : Oom.Miss false q952 → False) (q953 : Oom.Miss false q861 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q954) → Oom.Miss false q673 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q951 (Oom.dot (Int.negSucc 0) q857 q771))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q951 (Oom.dot (Int.negSucc 0) q857 q774))) → Oom.Miss false q635 → Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) q951 (Oom.dot (Int.negSucc 0) q857 q775))) → Oom.Miss true q928 → Oom.Miss true q637 → Oom.Miss true q865 → False) (q955 : Oom.Miss false q861) (q956 : Oom.Miss false q773)
     (q957 : Oom.Miss false q673) (q958 : Oom.Miss false q862) (q959 : Oom.Miss false q863) (q960 : Oom.Miss false q635) (q961 : Oom.Miss true q864) (q962 : Oom.Miss true q928) (q963 : Oom.Miss true q637) (q964 : Oom.Miss true q865) =>
     have q986 := (fun (q966 : Oom.Holds false q952) => have q970 := (Oom.fuse_pos _ _ _ _ _ _ q969 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q956 q966 :); have q974 := (Oom.fuse_pos _ _ _ _ _ _ q973
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q958 q966 :); have q979 := (Oom.fuse_pos _ _ _ _ _ _ q978 rfl rfl rfl false _ q959 q966 :);
     have q984 := (Oom.fuse_pos _ _ _ _ _ _ q983 rfl rfl rfl true _ q961 q966 :); (q953 q955 q970 q957 q974 q979 q960 q984 q962 q963 q964 :) :); (Oom.pivot _ _ (fun (q965 : Oom.Miss false q952) => q950 q965) q986 :)
   let q990 := Oom.dot (Int.negSucc 0) q925 Oom.dotZ
   have q992 := fun (q989 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q951 q990))) => Oom.Laws.V_le _ _ (Scale.h_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q925 q951 _ q990 rfl) q989)
   have q993 := Oom.fuse_right _ _ _ _ _ _ q125 q768 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q994 := Oom.fuse_left _ _ _ _ _ _ q993 q925 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q995 := Oom.fuse_cancel _ _ _ _ _ _ q994 q951 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q996 := Oom.fuse_both _ _ _ _ _ _ q995 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q997 := Oom.FM.Forward.toHolds _ q926 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
   have q998 := Oom.fuse_cancel _ _ _ _ _ _ q113 q768 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q999 := Oom.fuse_cancel _ _ _ _ _ _ q998 q925 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1000 := Oom.fuse_both _ _ _ _ _ _ q999 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1001 := Oom.fuse_pos _ _ _ _ _ _ q1000 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q997
   have q1002 := Oom.fuse_neg _ _ _ _ _ _ q996 rfl rfl rfl false false q1001
   let q1004 := Oom.L (2 ^ c.h * c.h / c.s ^ 4)
   let q1005 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1004 q954)
   let q1007 := Oom.dot (Int.negSucc 0) q1004 Oom.dotZ
   let q1008 := Oom.dot (Int.negSucc 0) q857 q672
   let q1009 := Oom.dot (Int.negSucc 0) q350 q634
   let q1010 := Oom.dot (Int.negSucc 0) q857 q1009
   let q1011 := Oom.dot (Int.ofNat 105) q220 Oom.dotZ
   let q1012 := Oom.dot (Int.negSucc 0) q350 q1011
   let q1013 := Oom.dot (Int.ofNat 1) q951 (Oom.dot (Int.negSucc 0) q857 q1012)
   have q1027 := Oom.fuse_right _ _ _ _ _ _ q113 q529 (Int.negSucc 9999) (Int.negSucc 9999) rfl
   have q1028 := Oom.fuse_right _ _ _ _ _ _ q1027 q220 (Int.ofNat 4) (Int.ofNat 4) rfl
   have q1029 := Oom.fuse_right _ _ _ _ _ _ q1028 q951 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1030 := Oom.fuse_cancel _ _ _ _ _ _ q1029 q1004 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1031 := Oom.fuse_both _ _ _ _ _ _ q1030 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1033 := Oom.fuse_left _ _ _ _ _ _ q1028 q857 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1034 := Oom.fuse_right _ _ _ _ _ _ q1033 q951 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1035 := Oom.fuse_cancel _ _ _ _ _ _ q1034 q1004 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1036 := Oom.fuse_both _ _ _ _ _ _ q1035 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1038 := Oom.fuse_left _ _ _ _ _ _ q1028 q350 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1039 := Oom.fuse_left _ _ _ _ _ _ q1038 q857 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1040 := Oom.fuse_right _ _ _ _ _ _ q1039 q951 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1041 := Oom.fuse_cancel _ _ _ _ _ _ q1040 q1004 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1042 := Oom.fuse_both _ _ _ _ _ _ q1041 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1044 := Oom.fuse_both _ _ _ _ _ _ q1027 q220 (Int.negSucc 31) (Int.ofNat 4) (Int.negSucc 27) rfl
   have q1045 := Oom.fuse_left _ _ _ _ _ _ q1044 q350 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1046 := Oom.fuse_left _ _ _ _ _ _ q1045 q857 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1047 := Oom.fuse_right _ _ _ _ _ _ q1046 q951 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1048 := Oom.fuse_cancel _ _ _ _ _ _ q1047 q1004 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1049 := Oom.fuse_both _ _ _ _ _ _ q1048 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q1051 := Oom.fuse_both _ _ _ _ _ _ q1027 q220 (Int.ofNat 105) (Int.ofNat 4) (Int.ofNat 109) rfl
   have q1052 := Oom.fuse_left _ _ _ _ _ _ q1051 q350 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1053 := Oom.fuse_left _ _ _ _ _ _ q1052 q857 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1054 := Oom.fuse_cancel _ _ _ _ _ _ q1053 q951 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1055 := Oom.fuse_cancel _ _ _ _ _ _ q1054 q1004 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1056 := Oom.fuse_both _ _ _ _ _ _ q1055 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1060 := fun (q1003 : Oom.Miss false q1005 → False) (q1006 : Oom.Miss false q861 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1007) → Oom.Miss false q673 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1004 q860)) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1004 q1008)) → Oom.Miss false q635 → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1004 q1010)) → Oom.Miss true q928 → Oom.Miss true q637 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1004 q1013)) → False) (q1014 : Oom.Miss false q861) (q1015 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU q954)) (q1016 : Oom.Miss false q673) (q1017 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q951 (Oom.dot (Int.negSucc 0) q857 q771)))) (q1018 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q951 (Oom.dot (Int.negSucc 0) q857 q774)))) (q1019 : Oom.Miss false q635) (q1020 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) q951 (Oom.dot
     (Int.negSucc 0) q857 q775)))) (q1021 : Oom.Miss true q928) (q1022 : Oom.Miss true q637) (q1023 : Oom.Miss true q865) => have q1025 := (fun (q1024 : Oom.Miss false q1005) => q1003 q1024 :); have q1059 := (fun
     (q1026 : Oom.Holds false q1005) => have q1032 := (Oom.fuse_pos _ _ _ _ _ _ q1031 rfl rfl rfl false _ q1015 q1026 :); have q1037 := (Oom.fuse_pos _ _ _ _ _ _ q1036 rfl rfl rfl false _ q1017 q1026 :);
     have q1043 := (Oom.fuse_pos _ _ _ _ _ _ q1042 rfl rfl rfl false _ q1018 q1026 :); have q1050 := (Oom.fuse_pos _ _ _ _ _ _ q1049 rfl rfl rfl true _ q1020 q1026 :);
     have q1057 := (Oom.fuse_pos _ _ _ _ _ _ q1056 rfl rfl rfl true _ q1023 q1026 :); (q1006 q1014 q1032 q1016 q1037 q1043 q1019 q1050 q1021 q1022 q1057 :) :); (Oom.pivot _ _ q1025 q1059 :)
   let q1062 := Oom.L (c.s ^ 4)
   let q1063 := Oom.L (2 ^ c.h * c.h)
   let q1065 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1062 Oom.dotZ)
   have q1066 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
   have q1067 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q1066)
   have q1068 := Oom.binary_eq _ _ (Scale.h_eq c) (Binary.pow (shield 10000) q1067)
   have q1069 := Oom.binary_eq _ _ (@Level.d_pow c l) (Binary.pow l.dBits q1066)
   have q1070 := Binary.pow 4 (Oom.binary_eq _ _ (Oom.eq_bwd _ _ short) q1069)
   have q1072 := fun (q1061 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1004 (Oom.dot (Int.ofNat 1) q1062 (Oom.dot (Int.negSucc 0) q1063 Oom.dotZ))))) (q1064 : Oom.Miss false q1065) =>
     Oom.Laws.L_div_exact _ _ _ rfl (Binary.mul (Binary.pow c.h q1066) q1068) q1070 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1004 _ _ _ (@Oom.Order.step _ _ q1063 q1062 _ _ rfl) rfl) q1061) q1064
   have q1073 := Oom.fuse_right _ _ _ _ _ _ q125 q529 (Int.negSucc 9999) (Int.ofNat 10000) rfl
   have q1074 := Oom.fuse_right _ _ _ _ _ _ q1073 q220 (Int.ofNat 4) (Int.negSucc 3) rfl
   have q1075 := Oom.fuse_right _ _ _ _ _ _ q1074 q951 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1076 := Oom.fuse_left _ _ _ _ _ _ q1075 q1063 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1077 := Oom.fuse_left _ _ _ _ _ _ q1076 q1062 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1078 := Oom.fuse_cancel _ _ _ _ _ _ q1077 q1004 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1079 := Oom.fuse_both _ _ _ _ _ _ q1078 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1080 := Oom.fuse_left _ _ _ _ _ _ q113 q529 (Int.ofNat 10000) (Int.ofNat 10000) rfl
   have q1081 := Oom.fuse_cancel _ _ _ _ _ _ q1080 q220 (Int.negSucc 3) (Int.ofNat 4) rfl
   have q1082 := Oom.fuse_left _ _ _ _ _ _ q1081 q951 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1083 := Oom.fuse_left _ _ _ _ _ _ q1082 q1063 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1084 := Oom.fuse_cancel _ _ _ _ _ _ q1083 q1062 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1085 := Oom.fuse_both _ _ _ _ _ _ q1084 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1086 := Oom.fuse_cancel _ _ _ _ _ _ q113 q529 (Int.ofNat 10000) (Int.negSucc 9999) rfl
   have q1087 := Oom.fuse_cancel _ _ _ _ _ _ q1086 q951 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1088 := Oom.fuse_cancel _ _ _ _ _ _ q1087 q1063 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1089 := Oom.fuse_both _ _ _ _ _ _ q1088 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1090 := Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ (2 ^ c.h * c.h :))
   let q1091 := Oom.L (2 ^ c.h)
   have q1092 := Oom.fuse_left _ _ _ _ _ _ q1073 (Oom.L c.h) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1093 := Oom.fuse_right _ _ _ _ _ _ q1092 q951 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1094 := Oom.fuse_left _ _ _ _ _ _ q1093 q1091 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1095 := Oom.fuse_cancel _ _ _ _ _ _ q1094 q1063 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1096 := Oom.fuse_both _ _ _ _ _ _ q1095 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1097 := Oom.fuse_left _ _ _ _ _ _ q1080 (Oom.L c.h) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1098 := Oom.fuse_cancel _ _ _ _ _ _ q1097 q951 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1099 := Oom.fuse_cancel _ _ _ _ _ _ q1098 q1091 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1100 := Oom.fuse_both _ _ _ _ _ _ q1099 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q1102 := Oom.L (c.p ^ shield 10000)
   let q1103 := Oom.dot (Int.negSucc 0) q1102 Oom.dotZ
   have q1105 := fun (q1101 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.h) q1103))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.h_eq c))) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q1102 _ _ q1103 rfl) q1101)
   have q1106 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
   have q1107 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
   have q1108 := Oom.fuse_right _ _ _ _ _ _ q1107 q529 (Int.negSucc 9999) (Int.ofNat 1) rfl
   have q1109 := Oom.fuse_left _ _ _ _ _ _ q1108 (Oom.L c.p) (Int.negSucc 9999) (Int.negSucc 0) rfl
   have q1110 := Oom.fuse_cancel _ _ _ _ _ _ q1109 q1102 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1111 := Oom.fuse_both _ _ _ _ _ _ q1110 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1114 := fun (q1112 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.p) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
     (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q1112)
   have q1115 := Oom.fuse_right _ _ _ _ _ _ q125 q529 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1116 := Oom.fuse_left _ _ _ _ _ _ q1115 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1117 := Oom.fuse_cancel _ _ _ _ _ _ q1116 (Oom.L c.p) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1118 := Oom.fuse_both _ _ _ _ _ _ q1117 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1119 := Oom.fuse_cancel _ _ _ _ _ _ q113 q529 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1120 := Oom.fuse_cancel _ _ _ _ _ _ q1119 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1121 := Oom.fuse_both _ _ _ _ _ _ q1120 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1122 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
   have q1123 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.negSucc 0) q529 Oom.dotZ)) :) q1122
   have q1124 := Oom.fuse_pos _ _ _ _ _ _ q1121 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1123
   have q1125 := Oom.fuse_neg _ _ _ _ _ _ q1118 rfl rfl rfl false false q1124
   have q1126 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1114 q1125)
   have q1127 := Oom.fuse_cancel _ _ _ _ _ _ q1119 (Oom.L c.p) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1128 := Oom.fuse_both _ _ _ _ _ _ q1127 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1129 := Oom.fuse_pos _ _ _ _ _ _ q1128 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1126
   have q1130 := Oom.fuse_neg _ _ _ _ _ _ q1111 rfl rfl rfl false false q1129
   have q1131 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1102 (Oom.dot (Int.negSucc 9999) (Oom.L c.p) Oom.dotZ)))) _ q1106 q1130
   have q1132 := Oom.fuse_cancel _ _ _ _ _ _ q1086 q1102 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1133 := Oom.fuse_both _ _ _ _ _ _ q1132 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1134 := Oom.fuse_pos _ _ _ _ _ _ q1133 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1131)
   have q1135 := Oom.fuse_left _ _ _ _ _ _ q1073 q1102 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1136 := Oom.fuse_cancel _ _ _ _ _ _ q1135 (Oom.L c.h) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1137 := Oom.fuse_both _ _ _ _ _ _ q1136 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1138 := Oom.fuse_neg _ _ _ _ _ _ q1137 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1134
   have q1139 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1105 q1138)
   have q1140 := Oom.fuse_cancel _ _ _ _ _ _ q1086 (Oom.L c.h) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1141 := Oom.fuse_both _ _ _ _ _ _ q1140 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1142 := Oom.fuse_pos _ _ _ _ _ _ q1141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1139
   have q1143 := Oom.fuse_pos _ _ _ _ _ _ q1100 rfl rfl rfl true _ q1142 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_powTwo_lo _ _ rfl))
   have q1144 := Oom.fuse_neg _ _ _ _ _ _ q1096 rfl rfl rfl false false q1143
   have q1145 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q124 q218)
   have q1146 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q1147 := Oom.fuse_cancel _ _ _ _ _ _ q1146 q107 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1148 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q1149 := Oom.fuse_both _ _ _ _ _ _ q1147 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q1148
   have q1150 := Oom.fuse_pos _ _ _ _ _ _ q1149 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1145
   have q1151 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q581 q591)
   have q1152 := Oom.fuse_right _ _ _ _ _ _ q562 q107 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
   have q1153 := Oom.fuse_cancel _ _ _ _ _ _ q1152 q529 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1154 := Oom.fuse_both _ _ _ _ _ _ q1153 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1155 := Oom.fuse_pos _ _ _ _ _ _ q1154 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1150 q1151
   have q1156 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q823 q855)
   have q1157 := Oom.fuse_cancel _ _ _ _ _ _ q811 q768 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
   have q1158 := Oom.fuse_both _ _ _ _ _ _ q1157 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1159 := Oom.fuse_pos _ _ _ _ _ _ q1158 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1155 q1156
   have q1160 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q992 q1002)
   have q1161 := Oom.fuse_right _ _ _ _ _ _ q113 q768 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
   have q1162 := Oom.fuse_cancel _ _ _ _ _ _ q1161 q951 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1163 := Oom.fuse_both _ _ _ _ _ _ q1162 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1164 := Oom.fuse_pos _ _ _ _ _ _ q1163 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1159 q1160
   have q1165 := Oom.fuse_right _ _ _ _ _ _ q113 q951 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1166 := Oom.fuse_cancel _ _ _ _ _ _ q1165 q1091 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1167 := Oom.fuse_both _ _ _ _ _ _ q1166 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1168 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.h :))
   have q1169 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1091 (Oom.dot (Int.negSucc 0) q951 Oom.dotZ))) q1168
   have q1170 := Oom.fuse_pos _ _ _ _ _ _ q1167 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1164 q1169
   let q1171 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1063 (Oom.dot (Int.negSucc 0) q951 q676))
   have q1172 := Oom.FM.Forward.constImp (Oom.Miss false q1171) _ q1170
   have q1173 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q1174 := Oom.fuse_cancel _ _ _ _ _ _ q1173 q107 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1175 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q1176 := Oom.fuse_both _ _ _ _ _ _ q1174 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q1175
   have q1177 := Oom.fuse_pos _ _ _ _ _ _ q1176 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1145
   have q1178 := Oom.fuse_right _ _ _ _ _ _ q569 q107 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
   have q1179 := Oom.fuse_cancel _ _ _ _ _ _ q1178 q529 (Int.negSucc 9999) (Int.ofNat 1) rfl
   have q1180 := Oom.fuse_both _ _ _ _ _ _ q1179 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1181 := Oom.fuse_pos _ _ _ _ _ _ q1180 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1177 q1151
   have q1182 := Oom.fuse_cancel _ _ _ _ _ _ q1027 (Oom.L c.h) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1183 := Oom.fuse_both _ _ _ _ _ _ q1182 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1184 := Oom.fuse_pos _ _ _ _ _ _ q1183 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1181 q1139
   have q1185 := Oom.FM.Forward.constImp (Oom.Miss false q1171) _ q1184
   have q1186 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1063 (Oom.dot (Int.negSucc 0) q1091 (Oom.dot (Int.negSucc 0) (Oom.L c.h) Oom.dotZ))))) (Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1091 Oom.dotZ))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.h) Oom.dotZ))) _ q1090 q1144 q1172 q1185
   have q1187 := Oom.fuse_pos _ _ _ _ _ _ q1089 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1186)
   have q1188 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
   have q1189 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
   have q1190 := Oom.fuse_right _ _ _ _ _ _ q1189 q220 (Int.ofNat 4) (Int.negSucc 0) rfl
   have q1191 := Oom.fuse_left _ _ _ _ _ _ q1190 q252 (Int.ofNat 4) (Int.ofNat 1) rfl
   have q1192 := Oom.fuse_cancel _ _ _ _ _ _ q1191 q1062 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1193 := Oom.fuse_both _ _ _ _ _ _ q1192 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1194 := Oom.fuse_cancel _ _ _ _ _ _ q113 q220 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1195 := Oom.fuse_cancel _ _ _ _ _ _ q1194 q252 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1196 := Oom.fuse_both _ _ _ _ _ _ q1195 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1197 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q252 q238)) q269
   have q1198 := Oom.fuse_pos _ _ _ _ _ _ q1196 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1197
   have q1199 := Oom.fuse_neg _ _ _ _ _ _ q1193 rfl rfl rfl false false q1198
   let q1201 := Oom.L (shield 1000000000000000000 * c.dT)
   have q1203 := fun (q1200 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q220 (Oom.dot (Int.negSucc 0) q1201 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Level.d_strong c l) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q1201 q220 _ _ rfl) q1200)
   have q1208 := fun (q1204 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1201 (Oom.dot (Int.negSucc 0) (Oom.L c.dT) (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))))
     (q1205 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))) (q1206 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L c.dT) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1201 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q1204) q1205 q1206
   have q1209 := Oom.fuse_left _ _ _ _ _ _ q125 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1210 := Oom.fuse_left _ _ _ _ _ _ q1209 (Oom.L c.dT) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1211 := Oom.fuse_cancel _ _ _ _ _ _ q1210 q1201 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1212 := @Eq.refl ℤ (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000059)
   have q1213 := Oom.fuse_both _ _ _ _ _ _ q1211 Oom.dotU (Int.ofNat 0) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058)
     (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000059) q1212
   have q1216 := fun (q1214 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.dT) (Oom.dot (Int.negSucc 0) (Oom.L (c.S ^ 4)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
     (Scale.dT_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q1214)
   have q1217 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.S ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
   have q1220 := fun (q1218 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.S) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dS)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
     (Scale.S_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q1218)
   have q1221 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dS :))
   have q1222 := Oom.fuse_left _ _ _ _ _ _ q125 (Oom.V c.dS) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1223 := Oom.fuse_cancel _ _ _ _ _ _ q1222 (Oom.L (2 ^ c.dS) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1224 := Oom.fuse_both _ _ _ _ _ _ q1223 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
   have q1225 := Oom.fuse_neg _ _ _ _ _ _ q1224 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q212
   have q1226 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dS)) (Oom.dot (Int.negSucc 0) (Oom.V c.dS) Oom.dotZ))) :) _ q1221 q1225
   have q1227 := Oom.fuse_cancel _ _ _ _ _ _ q113 (Oom.L (2 ^ c.dS) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1228 := Oom.fuse_both _ _ _ _ _ _ q1227 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.ofNat 0) rfl
   have q1229 := Oom.fuse_pos _ _ _ _ _ _ q1228 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1226)
   have q1230 := Oom.fuse_left _ _ _ _ _ _ q125 (Oom.L (2 ^ c.dS) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1231 := Oom.fuse_cancel _ _ _ _ _ _ q1230 (Oom.L c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1232 := Oom.fuse_both _ _ _ _ _ _ q1231 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q198
   have q1233 := Oom.fuse_neg _ _ _ _ _ _ q1232 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1229
   have q1234 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1220 q1233)
   have q1235 := Oom.fuse_cancel _ _ _ _ _ _ q113 (Oom.L c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1236 := Oom.fuse_both _ _ _ _ _ _ q1235 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.ofNat 0) rfl
   have q1237 := Oom.fuse_pos _ _ _ _ _ _ q1236 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1234
   have q1238 := Oom.fuse_left _ _ _ _ _ _ q1189 (Oom.L c.S) (Int.negSucc 3) (Int.negSucc 0) rfl
   have q1239 := Oom.fuse_cancel _ _ _ _ _ _ q1238 (Oom.L (c.S ^ 4) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1240 := Oom.fuse_both _ _ _ _ _ _ q1239 Oom.dotU (Int.ofNat 0) (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
   have q1241 := Oom.fuse_neg _ _ _ _ _ _ q1240 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1237
   have q1242 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (c.S ^ 4)) (Oom.dot (Int.negSucc 3) (Oom.L c.S) Oom.dotZ))) :) _ q1217 q1241
   have q1243 := Oom.fuse_cancel _ _ _ _ _ _ q113 (Oom.L (c.S ^ 4) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1244 := Oom.fuse_both _ _ _ _ _ _ q1243 Oom.dotU (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.ofNat 0) rfl
   have q1245 := Oom.fuse_pos _ _ _ _ _ _ q1244 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1242)
   have q1246 := Oom.fuse_left _ _ _ _ _ _ q125 (Oom.L (c.S ^ 4) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1247 := Oom.fuse_cancel _ _ _ _ _ _ q1246 (Oom.L c.dT) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1248 := @Eq.refl ℤ (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000)
   have q1249 := Oom.fuse_both _ _ _ _ _ _ q1247 Oom.dotU (Int.ofNat 0) (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000) q1248
   have q1250 := Oom.fuse_neg _ _ _ _ _ _ q1249 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1245
   have q1251 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1216 q1250)
   have q1252 := Oom.fuse_left _ _ _ _ _ _ q113 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1253 := Oom.fuse_cancel _ _ _ _ _ _ q1252 (Oom.L c.dT) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1254 := Oom.fuse_both _ _ _ _ _ _ q1253 Oom.dotU (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000059) (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
   have q1255 := Oom.fuse_cancel _ _ _ _ _ _ q113 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1256 := Oom.fuse_both _ _ _ _ _ _ q1255 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
   have q1257 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
   have q1258 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) q1257
   have q1259 := Oom.fuse_pos _ _ _ _ _ _ q1256 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1258
   have q1260 := Oom.fuse_pos _ _ _ _ _ _ q1254 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1259 q1251
   have q1261 := Oom.fuse_neg _ _ _ _ _ _ q1213 rfl rfl rfl false false q1260
   have q1262 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 60)
   have q1263 := Oom.fuse_cancel _ _ _ _ _ _ q1262 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1264 := Oom.fuse_both _ _ _ _ _ _ q1263 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
   have q1265 := Oom.fuse_pos _ _ _ _ _ _ q1264 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1258
   let q1266 := Oom.dot (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058) Oom.dotU (Oom.dot (Int.ofNat 1) q1201 Oom.dotZ)
   have q1267 := Oom.FM.Forward.constImp (Oom.Miss false q1266) _ q1265
   have q1268 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000001)
   have q1269 := Oom.fuse_cancel _ _ _ _ _ _ q1268 (Oom.L c.dT) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1270 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000)
   have q1271 := Oom.fuse_both _ _ _ _ _ _ q1269 Oom.dotU (Int.negSucc 0) (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q1270
   have q1272 := Oom.fuse_pos _ _ _ _ _ _ q1271 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1251
   have q1273 := Oom.FM.Forward.constImp (Oom.Miss false q1266) _ q1272
   have q1274 := Oom.FM.Forward.lift3 _ _ _ _ q1208 q1261 q1267 q1273
   have q1275 := Oom.fuse_cancel _ _ _ _ _ _ q113 q1201 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1276 := Oom.fuse_both _ _ _ _ _ _ q1275 Oom.dotU (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000059) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058)
     (Int.ofNat 0) rfl
   have q1277 := Oom.fuse_pos _ _ _ _ _ _ q1276 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1274)
   have q1278 := Oom.fuse_left _ _ _ _ _ _ q125 q1201 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1279 := Oom.fuse_cancel _ _ _ _ _ _ q1278 q220 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1280 := Oom.fuse_both _ _ _ _ _ _ q1279 Oom.dotU (Int.ofNat 0) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058)
     (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000059) q1212
   have q1281 := Oom.fuse_neg _ _ _ _ _ _ q1280 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1277
   have q1282 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1203 q1281)
   have q1283 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 16000000000000000000000000000000000000000000000000000000000000000000000237)
   have q1284 := Oom.fuse_cancel _ _ _ _ _ _ q1283 q220 (Int.negSucc 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1285 := @Eq.refl ℤ (Int.negSucc 16000000000000000000000000000000000000000000000000000000000000000000000236)
   have q1286 := Oom.fuse_both _ _ _ _ _ _ q1284 Oom.dotU (Int.negSucc 0) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058) (Int.negSucc 0) q1285
   have q1287 := Oom.fuse_pos _ _ _ _ _ _ q1286 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1282
   have q1288 := Oom.fuse_right _ _ _ _ _ _ q125 q220 (Int.ofNat 4) (Int.negSucc 3) rfl
   have q1289 := Oom.fuse_cancel _ _ _ _ _ _ q1288 q1062 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1290 := Oom.fuse_both _ _ _ _ _ _ q1289 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1291 := Oom.fuse_neg _ _ _ _ _ _ q1290 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1287
   have q1292 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1062 (Oom.dot (Int.ofNat 4) q252 Oom.dotZ)))) (Oom.Miss false q1065) _ q1188 q1199 q1291
   have q1293 := Oom.fuse_pos _ _ _ _ _ _ q1085 rfl rfl rfl true _ q1187 (Oom.FM.Forward.toHolds _ _ q1292)
   have q1294 := Oom.fuse_neg _ _ _ _ _ _ q1079 rfl rfl rfl false false q1293
   have q1295 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
   have q1296 := Oom.fuse_right _ _ _ _ _ _ q1189 q220 (Int.negSucc 3) (Int.ofNat 1) rfl
   have q1297 := Oom.fuse_left _ _ _ _ _ _ q1296 q252 (Int.negSucc 3) (Int.negSucc 0) rfl
   have q1298 := Oom.fuse_cancel _ _ _ _ _ _ q1297 q1062 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1299 := Oom.fuse_both _ _ _ _ _ _ q1298 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1300 := Oom.fuse_neg _ _ _ _ _ _ q1299 rfl rfl rfl false false q346
   have q1301 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1062 (Oom.dot (Int.negSucc 3) q252 Oom.dotZ)))) _ q1295 q1300
   have q1302 := Oom.fuse_right _ _ _ _ _ _ q113 q220 (Int.negSucc 3) (Int.negSucc 3) rfl
   have q1303 := Oom.fuse_cancel _ _ _ _ _ _ q1302 q1062 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1304 := Oom.fuse_both _ _ _ _ _ _ q1303 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1305 := Oom.fuse_pos _ _ _ _ _ _ q1286 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1282
   have q1306 := Oom.fuse_pos _ _ _ _ _ _ q1304 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1305 (Oom.FM.Forward.toHolds _ _ q1301)
   have q1307 := Oom.FM.Forward.constImp (Oom.Miss false q1005) _ q1306
   let q1309 := Oom.L c.P
   let q1310 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1309 q1007)
   let q1312 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1309 Oom.dotZ)
   let q1313 := Oom.dot (Int.negSucc 0) q1309 q860
   have q1327 := Oom.fuse_right _ _ _ _ _ _ q113 q1004 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1328 := Oom.fuse_cancel _ _ _ _ _ _ q1327 q1309 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1329 := Oom.fuse_both _ _ _ _ _ _ q1328 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1331 := Oom.fuse_left _ _ _ _ _ _ q113 q857 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1332 := Oom.fuse_right _ _ _ _ _ _ q1331 q1004 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1333 := Oom.fuse_cancel _ _ _ _ _ _ q1332 q1309 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1334 := Oom.fuse_both _ _ _ _ _ _ q1333 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1336 := Oom.fuse_left _ _ _ _ _ _ q113 q350 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1337 := Oom.fuse_left _ _ _ _ _ _ q1336 q857 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1338 := Oom.fuse_right _ _ _ _ _ _ q1337 q1004 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1339 := Oom.fuse_cancel _ _ _ _ _ _ q1338 q1309 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1340 := Oom.fuse_both _ _ _ _ _ _ q1339 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1342 := Oom.fuse_left _ _ _ _ _ _ q113 q220 (Int.negSucc 31) (Int.negSucc 31) rfl
   have q1343 := Oom.fuse_left _ _ _ _ _ _ q1342 q350 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1344 := Oom.fuse_left _ _ _ _ _ _ q1343 q857 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1345 := Oom.fuse_right _ _ _ _ _ _ q1344 q1004 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1346 := Oom.fuse_cancel _ _ _ _ _ _ q1345 q1309 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1347 := Oom.fuse_both _ _ _ _ _ _ q1346 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q1349 := Oom.fuse_left _ _ _ _ _ _ q113 q220 (Int.ofNat 105) (Int.ofNat 105) rfl
   have q1350 := Oom.fuse_left _ _ _ _ _ _ q1349 q350 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1351 := Oom.fuse_left _ _ _ _ _ _ q1350 q857 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1352 := Oom.fuse_left _ _ _ _ _ _ q1351 q951 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1353 := Oom.fuse_right _ _ _ _ _ _ q1352 q1004 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1354 := Oom.fuse_cancel _ _ _ _ _ _ q1353 q1309 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1355 := Oom.fuse_both _ _ _ _ _ _ q1354 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1359 := fun (q1308 : Oom.Miss false q1310 → False) (q1311 : Oom.Miss false q861 → Oom.Miss false q1312 → Oom.Miss false q673 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1313) → Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1309 q1008)) → Oom.Miss false q635 → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) q1309 q1010)) → Oom.Miss true q928 → Oom.Miss true q637 → Oom.Miss true
     (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1309 q1013)) → False) (q1314 : Oom.Miss false q861) (q1315 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1007)) (q1316 : Oom.Miss false q673) (q1317 : Oom.Miss false
     (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1004 q860))) (q1318 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1004 q1008))) (q1319 : Oom.Miss false q635) (q1320 : Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) q1004 q1010))) (q1321 : Oom.Miss true q928) (q1322 : Oom.Miss true q637) (q1323 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1004 q1013))) =>
     have q1325 := (fun (q1324 : Oom.Miss false q1310) => q1308 q1324 :); have q1358 := (fun (q1326 : Oom.Holds false q1310) => have q1330 := (Oom.fuse_pos _ _ _ _ _ _ q1329 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1315 q1326 :); have q1335 := (Oom.fuse_pos _ _ _ _ _ _ q1334 rfl rfl rfl false _ q1317 q1326 :); have q1341 := (Oom.fuse_pos _ _ _ _ _ _ q1340 rfl rfl rfl false _ q1318 q1326 :);
     have q1348 := (Oom.fuse_pos _ _ _ _ _ _ q1347 rfl rfl rfl true _ q1320 q1326 :); have q1356 := (Oom.fuse_pos _ _ _ _ _ _ q1355 rfl rfl rfl true _ q1323 q1326 :); (q1311 q1314 q1330 q1316 q1335 q1341 q1319 q1348 q1321 q1322 q1356 :) :);
     (Oom.pivot _ _ q1325 q1358 :)
   have q1362 := fun (q1360 : Oom.Miss false q1310) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (@Scale.P_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1004 q1309 _ q1007 rfl) q1360)
   let q1364 := Oom.L (l.t * c.P)
   let q1365 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1364 q1313)
   let q1367 := Oom.dot (Int.negSucc 0) q1364 Oom.dotZ
   let q1368 := Oom.dot (Int.ofNat 1) q951 q1012
   have q1382 := Oom.fuse_right _ _ _ _ _ _ q113 q857 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1383 := Oom.fuse_right _ _ _ _ _ _ q1382 q1309 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1384 := Oom.fuse_cancel _ _ _ _ _ _ q1383 q1364 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1385 := Oom.fuse_both _ _ _ _ _ _ q1384 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1387 := Oom.fuse_right _ _ _ _ _ _ q1336 q857 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1388 := Oom.fuse_right _ _ _ _ _ _ q1387 q1309 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1389 := Oom.fuse_cancel _ _ _ _ _ _ q1388 q1364 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1390 := Oom.fuse_both _ _ _ _ _ _ q1389 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1392 := Oom.fuse_right _ _ _ _ _ _ q1343 q857 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1393 := Oom.fuse_right _ _ _ _ _ _ q1392 q1309 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1394 := Oom.fuse_cancel _ _ _ _ _ _ q1393 q1364 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1395 := Oom.fuse_both _ _ _ _ _ _ q1394 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
   have q1397 := Oom.fuse_right _ _ _ _ _ _ q1350 q857 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1398 := Oom.fuse_left _ _ _ _ _ _ q1397 q951 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1399 := Oom.fuse_right _ _ _ _ _ _ q1398 q1309 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1400 := Oom.fuse_cancel _ _ _ _ _ _ q1399 q1364 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1401 := Oom.fuse_both _ _ _ _ _ _ q1400 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1405 := fun (q1363 : Oom.Miss false q1365 → Oom.Miss false q861 → Oom.Miss false q1312 → False) (q1366 : Oom.Miss false q673 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1367) → Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1364 q672)) → Oom.Miss false q635 → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) q1364 q1009)) → Oom.Miss true q928 → Oom.Miss true q637 → Oom.Miss true
     (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1364 q1368)) → False) (q1369 : Oom.Miss false q861) (q1370 : Oom.Miss false q1312) (q1371 : Oom.Miss false q673) (q1372 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU q1313)) (q1373 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1309 q1008))) (q1374 : Oom.Miss false q635) (q1375 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1309 q1010))) (q1376 : Oom.Miss true q928) (q1377 : Oom.Miss true q637) (q1378 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1309 q1013))) => have q1380 := (fun
     (q1379 : Oom.Miss false q1365) => q1363 q1379 q1369 q1370 :); have q1404 := (fun (q1381 : Oom.Holds false q1365) => have q1386 := (Oom.fuse_pos _ _ _ _ _ _ q1385 rfl rfl rfl false _ q1372 q1381 :);
     have q1391 := (Oom.fuse_pos _ _ _ _ _ _ q1390 rfl rfl rfl false _ q1373 q1381 :); have q1396 := (Oom.fuse_pos _ _ _ _ _ _ q1395 rfl rfl rfl true _ q1375 q1381 :);
     have q1402 := (Oom.fuse_pos _ _ _ _ _ _ q1401 rfl rfl rfl true _ q1378 q1381 :); (q1366 q1371 q1386 q1391 q1374 q1396 q1376 q1377 q1402 :) :); (Oom.pivot _ _ q1380 q1404 :)
   have q1410 := fun (q1406 : Oom.Miss false q1365) (q1407 : Oom.Miss false q861) (q1408 : Oom.Miss false q1312) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1364 _ q1313 _
     (@Oom.Order.step _ _ q857 q1309 _ q860 rfl) rfl) q1406) q1407 q1408
   let q1412 := Oom.L (Level.B l)
   let q1413 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1412 q1367)
   let q1415 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1412 Oom.dotZ)
   let q1416 := Oom.dot (Int.negSucc 0) q1412 q672
   have q1428 := Oom.fuse_right _ _ _ _ _ _ q113 q1364 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1429 := Oom.fuse_cancel _ _ _ _ _ _ q1428 q1412 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1430 := Oom.fuse_both _ _ _ _ _ _ q1429 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1432 := Oom.fuse_right _ _ _ _ _ _ q1336 q1364 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1433 := Oom.fuse_cancel _ _ _ _ _ _ q1432 q1412 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1434 := Oom.fuse_both _ _ _ _ _ _ q1433 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1436 := Oom.fuse_right _ _ _ _ _ _ q1343 q1364 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1437 := Oom.fuse_cancel _ _ _ _ _ _ q1436 q1412 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1438 := Oom.fuse_both _ _ _ _ _ _ q1437 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
   have q1440 := Oom.fuse_left _ _ _ _ _ _ q1350 q951 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1441 := Oom.fuse_right _ _ _ _ _ _ q1440 q1364 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1442 := Oom.fuse_cancel _ _ _ _ _ _ q1441 q1412 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1443 := Oom.fuse_both _ _ _ _ _ _ q1442 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1447 := fun (q1411 : Oom.Miss false q1413 → False) (q1414 : Oom.Miss false q673 → Oom.Miss false q1415 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1416) → Oom.Miss false q635 → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU
     (Oom.dot (Int.negSucc 0) q1412 q1009)) → Oom.Miss true q928 → Oom.Miss true q637 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1412 q1368)) → False) (q1417 : Oom.Miss false q673) (q1418 : Oom.Miss false
     (Oom.dot (Int.negSucc 0) Oom.dotU q1367)) (q1419 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1364 q672))) (q1420 : Oom.Miss false q635) (q1421 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1364 q1009))) (q1422 : Oom.Miss true q928) (q1423 : Oom.Miss true q637) (q1424 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1364 q1368))) => have q1426 := (fun
     (q1425 : Oom.Miss false q1413) => q1411 q1425 :); have q1446 := (fun (q1427 : Oom.Holds false q1413) => have q1431 := (Oom.fuse_pos _ _ _ _ _ _ q1430 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1418 q1427 :); have q1435 := (Oom.fuse_pos _ _ _ _ _ _ q1434 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1419 q1427 :); have q1439 := (Oom.fuse_pos _ _ _ _ _ _ q1438
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1421 q1427 :); have q1444 := (Oom.fuse_pos _ _ _ _ _ _ q1443 rfl rfl rfl true _ q1424 q1427 :); (q1414 q1417 q1431 q1435 q1420 q1439 q1422 q1423 q1444 :) :);
     (Oom.pivot _ _ q1426 q1446 :)
   have q1450 := fun (q1448 : Oom.Miss false q1413) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ (Level.B l) (@Eq.refl ℕ (l.t * c.P))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1364 q1412 _ q1367 rfl) q1448)
   let q1452 := Oom.L (l.G * Level.B l)
   let q1453 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1452 q1416)
   let q1455 := Oom.dot (Int.negSucc 0) q1452 Oom.dotZ
   let q1456 := Oom.dot (Int.ofNat 1) q951 q1011
   have q1468 := Oom.fuse_right _ _ _ _ _ _ q113 q350 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1469 := Oom.fuse_right _ _ _ _ _ _ q1468 q1412 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1470 := Oom.fuse_cancel _ _ _ _ _ _ q1469 q1452 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1471 := Oom.fuse_both _ _ _ _ _ _ q1470 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1473 := Oom.fuse_right _ _ _ _ _ _ q1342 q350 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1474 := Oom.fuse_right _ _ _ _ _ _ q1473 q1412 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1475 := Oom.fuse_cancel _ _ _ _ _ _ q1474 q1452 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1476 := Oom.fuse_both _ _ _ _ _ _ q1475 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
   have q1478 := Oom.fuse_right _ _ _ _ _ _ q1349 q350 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1479 := Oom.fuse_left _ _ _ _ _ _ q1478 q951 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1480 := Oom.fuse_right _ _ _ _ _ _ q1479 q1412 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1481 := Oom.fuse_cancel _ _ _ _ _ _ q1480 q1452 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1482 := Oom.fuse_both _ _ _ _ _ _ q1481 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1485 := fun (q1451 : Oom.Miss false q1453 → Oom.Miss false q673 → Oom.Miss false q1415 → False) (q1454 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1455) → Oom.Miss false q635 → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU
     (Oom.dot (Int.negSucc 0) q1452 q634)) → Oom.Miss true q928 → Oom.Miss true q637 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1452 q1456)) → False) (q1457 : Oom.Miss false q673)
     (q1458 : Oom.Miss false q1415) (q1459 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1416)) (q1460 : Oom.Miss false q635) (q1461 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) q1412 q1009)))
     (q1462 : Oom.Miss true q928) (q1463 : Oom.Miss true q637) (q1464 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1412 q1368))) => have q1466 := (fun (q1465 : Oom.Miss false q1453) =>
     q1451 q1465 q1457 q1458 :); have q1484 := (fun (q1467 : Oom.Holds false q1453) => have q1472 := (Oom.fuse_pos _ _ _ _ _ _ q1471 rfl rfl rfl false _ q1459 q1467 :);
     have q1477 := (Oom.fuse_pos _ _ _ _ _ _ q1476 rfl rfl rfl true _ q1461 q1467 :); have q1483 := (Oom.fuse_pos _ _ _ _ _ _ q1482 rfl rfl rfl true _ q1464 q1467 :); (q1454 q1472 q1460 q1477 q1462 q1463 q1483 :) :);
     (Oom.pivot _ _ q1466 q1484 :)
   have q1490 := fun (q1486 : Oom.Miss false q1453) (q1487 : Oom.Miss false q673) (q1488 : Oom.Miss false q1415) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1452 _ q1416 _
     (@Oom.Order.step _ _ q350 q1412 _ q672 rfl) rfl) q1486) q1487 q1488
   let q1492 := Oom.L (Level.volume l)
   let q1493 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1492 q1455)
   let q1495 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1492 Oom.dotZ)
   let q1496 := Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) q1492 q634)
   have q1506 := Oom.fuse_right _ _ _ _ _ _ q113 q1452 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1507 := Oom.fuse_cancel _ _ _ _ _ _ q1506 q1492 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1508 := Oom.fuse_both _ _ _ _ _ _ q1507 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1510 := Oom.fuse_right _ _ _ _ _ _ q1342 q1452 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1511 := Oom.fuse_cancel _ _ _ _ _ _ q1510 q1492 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1512 := Oom.fuse_both _ _ _ _ _ _ q1511 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
   have q1514 := Oom.fuse_left _ _ _ _ _ _ q1349 q951 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1515 := Oom.fuse_right _ _ _ _ _ _ q1514 q1452 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1516 := Oom.fuse_cancel _ _ _ _ _ _ q1515 q1492 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1517 := Oom.fuse_both _ _ _ _ _ _ q1516 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1520 := fun (q1491 : Oom.Miss false q1493 → False) (q1494 : Oom.Miss false q1495 → Oom.Miss false q635 → Oom.Miss true q1496 → Oom.Miss true q928 → Oom.Miss true q637 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1492 q1456)) → False) (q1497 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1455)) (q1498 : Oom.Miss false q635) (q1499 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) q1452 q634)))
     (q1500 : Oom.Miss true q928) (q1501 : Oom.Miss true q637) (q1502 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1452 q1456))) => have q1504 := (fun (q1503 : Oom.Miss false q1493) => q1491 q1503 :);
     have q1519 := (fun (q1505 : Oom.Holds false q1493) => have q1509 := (Oom.fuse_pos _ _ _ _ _ _ q1508 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1497 q1505 :); have q1513 := (Oom.fuse_pos _ _ _ _ _ _ q1512
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1499 q1505 :); have q1518 := (Oom.fuse_pos _ _ _ _ _ _ q1517 rfl rfl rfl true _ q1502 q1505 :); (q1494 q1509 q1498 q1513 q1500 q1501 q1518 :) :);
     (Oom.pivot _ _ q1504 q1519 :)
   have q1522 := Oom.eq_le _ (Level.volume l) (@Eq.refl ℕ (l.G * Level.B l))
   have q1524 := fun (q1521 : Oom.Miss false q1493) => Oom.Laws.L_leRow _ _ q1522 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1452 q1492 _ q1455 rfl) q1521)
   let q1526 := Oom.V (2 ^ c.S)
   let q1527 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1526 (Oom.dot (Int.negSucc 0) q1492 q1011))
   have q1538 := Oom.fuse_right _ _ _ _ _ _ q113 q220 (Int.ofNat 105) (Int.ofNat 105) rfl
   have q1539 := Oom.fuse_left _ _ _ _ _ _ q1538 q951 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1540 := Oom.fuse_right _ _ _ _ _ _ q1539 q1492 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1541 := Oom.fuse_cancel _ _ _ _ _ _ q1540 q1526 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1542 := Oom.fuse_both _ _ _ _ _ _ q1541 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1545 := fun (q1525 : Oom.Miss false q1495 → Oom.Miss false q635 → Oom.Miss true q1527 → Oom.Miss true q1496 → Oom.Miss true q928 → Oom.Miss true q637 → False) (q1528 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1526 (Oom.dot (Int.ofNat 1) q951 Oom.dotZ))) → False) (q1529 : Oom.Miss false q1495) (q1530 : Oom.Miss false q635) (q1531 : Oom.Miss true q1496) (q1532 : Oom.Miss true q928) (q1533 : Oom.Miss true q637)
     (q1534 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1492 q1456))) => have q1536 := (fun (q1535 : Oom.Miss true q1527) => q1525 q1529 q1530 q1535 q1531 q1532 q1533 :); have q1544 := (fun
     (q1537 : Oom.Holds true q1527) => have q1543 := (Oom.fuse_pos _ _ _ _ _ _ q1542 rfl rfl rfl false _ q1534 q1537 :); (q1528 q1543 :) :); (Oom.pivot _ _ q1536 q1544 :)
   let q1547 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1526 q990)
   have q1558 := Oom.fuse_right _ _ _ _ _ _ q941 q925 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1559 := Oom.fuse_cancel _ _ _ _ _ _ q1558 q1526 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1560 := Oom.fuse_both _ _ _ _ _ _ q1559 Oom.dotU (Int.ofNat 18) (Int.ofNat 0) (Int.ofNat 18) (@Eq.refl ℤ (Int.ofNat 18))
   have q1563 := fun (q1546 : Oom.Miss false q1547 → False) (q1548 : Oom.Miss false q1495 → Oom.Miss false q635 → Oom.Miss true q1527 → Oom.Miss true q1496 → Oom.Miss true (Oom.dot (Int.ofNat 18) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1526 q776)) → Oom.Miss true q637 → False) (q1549 : Oom.Miss false q1495) (q1550 : Oom.Miss false q635) (q1551 : Oom.Miss true q1527) (q1552 : Oom.Miss true q1496) (q1553 : Oom.Miss true q928)
     (q1554 : Oom.Miss true q637) => have q1556 := (fun (q1555 : Oom.Miss false q1547) => q1546 q1555 :); have q1562 := (fun (q1557 : Oom.Holds false q1547) => have q1561 := (Oom.fuse_pos _ _ _ _ _ _ q1560 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1553 q1557 :); (q1548 q1549 q1550 q1551 q1552 q1561 q1554 :) :); (Oom.pivot _ _ q1556 q1562 :)
   let q1565 := Oom.V l.d
   let q1566 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1565 q990)
   have q1572 := Oom.fuse_right _ _ _ _ _ _ q113 q925 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1573 := Oom.fuse_left _ _ _ _ _ _ q1572 q1526 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1574 := Oom.fuse_cancel _ _ _ _ _ _ q1573 q1565 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1575 := Oom.fuse_both _ _ _ _ _ _ q1574 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1578 := fun (q1564 : Oom.Miss false q1566 → False) (q1567 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1565 (Oom.dot (Int.ofNat 1) q1526 Oom.dotZ))) → False) (q1568 : Oom.Miss false q1547) =>
     have q1570 := (fun (q1569 : Oom.Miss false q1566) => q1564 q1569 :); have q1577 := (fun (q1571 : Oom.Holds false q1566) => have q1576 := (Oom.fuse_pos _ _ _ _ _ _ q1575 rfl rfl rfl false _ q1568 q1571 :); (q1567 q1576 :) :);
     (Oom.pivot _ _ q1570 q1577 :)
   have q1581 := fun (q1579 : Oom.Miss false q1566) => Oom.Laws.V_le _ _ (@Level.d_strong c l) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q925 q1565 _ q990 rfl) q1579)
   have q1582 := Oom.fuse_right _ _ _ _ _ _ q125 q1526 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1583 := Oom.fuse_left _ _ _ _ _ _ q1582 (Oom.V c.s) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1584 := Oom.fuse_cancel _ _ _ _ _ _ q1583 q1565 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1585 := Oom.fuse_both _ _ _ _ _ _ q1584 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1586 := Oom.fuse_cancel _ _ _ _ _ _ q113 q1526 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1587 := Oom.fuse_cancel _ _ _ _ _ _ q1586 (Oom.V c.s) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1588 := Oom.fuse_both _ _ _ _ _ _ q1587 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1589 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V c.s) (Oom.dot (Int.ofNat 1) q1526 Oom.dotZ))) (Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Scale.s_eq c)))
   have q1590 := Oom.fuse_pos _ _ _ _ _ _ q1588 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1589
   have q1591 := Oom.fuse_neg _ _ _ _ _ _ q1585 rfl rfl rfl false false q1590
   have q1592 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1565 (Oom.dot (Int.ofNat 1) (Oom.V c.s) Oom.dotZ)))) _ (Oom.Laws.V_le _ _ (Oom.eq_le _ _ short)) q1591
   let q1594 := Oom.L (c.s ^ 32)
   let q1595 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1594 q634)
   let q1597 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1594 Oom.dotZ)
   let q1598 := Oom.dot (Int.negSucc 0) q1594 (Oom.dot (Int.negSucc 0) q1492 Oom.dotZ)
   let q1599 := Oom.dot (Int.negSucc 104) q220 Oom.dotZ
   let q1600 := Oom.dot (Int.negSucc 0) q1526 q1599
   have q1610 := Oom.fuse_right _ _ _ _ _ _ q113 q220 (Int.negSucc 31) (Int.negSucc 31) rfl
   have q1611 := Oom.fuse_cancel _ _ _ _ _ _ q1610 q1594 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1612 := Oom.fuse_both _ _ _ _ _ _ q1611 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1614 := Oom.fuse_left _ _ _ _ _ _ q1610 q1492 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1615 := Oom.fuse_cancel _ _ _ _ _ _ q1614 q1594 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1616 := Oom.fuse_both _ _ _ _ _ _ q1615 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
   have q1618 := Oom.fuse_both _ _ _ _ _ _ q113 q220 (Int.negSucc 104) (Int.negSucc 31) (Int.negSucc 136) rfl
   have q1619 := Oom.fuse_left _ _ _ _ _ _ q1618 q1526 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1620 := Oom.fuse_cancel _ _ _ _ _ _ q1619 q1594 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1621 := Oom.fuse_both _ _ _ _ _ _ q1620 Oom.dotU (Int.ofNat 18) (Int.ofNat 0) (Int.ofNat 18) (@Eq.refl ℤ (Int.ofNat 18))
   have q1623 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
   have q1624 := Oom.fuse_both _ _ _ _ _ _ q1623 q220 (Int.ofNat 2) (Int.negSucc 31) (Int.negSucc 14) rfl
   have q1625 := Oom.fuse_cancel _ _ _ _ _ _ q1624 q1594 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1626 := Oom.fuse_both _ _ _ _ _ _ q1625 Oom.dotU (Int.ofNat 76) (Int.ofNat 0) (Int.ofNat 38) rfl
   have q1629 := fun (q1593 : Oom.Miss false q1595 → False) (q1596 : Oom.Miss false q1495 → Oom.Miss false q1597 → Oom.Miss true q1527 → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q1598) → Oom.Miss true (Oom.dot (Int.ofNat 18) Oom.dotU
     (Oom.dot (Int.negSucc 0) q1594 q1600)) → Oom.Miss true (Oom.dot (Int.ofNat 76) Oom.dotU (Oom.dot (Int.negSucc 0) q1594 (Oom.dot (Int.ofNat 2) q220 Oom.dotZ))) → False) (q1601 : Oom.Miss false q1495) (q1602 : Oom.Miss false q635)
     (q1603 : Oom.Miss true q1527) (q1604 : Oom.Miss true q1496) (q1605 : Oom.Miss true (Oom.dot (Int.ofNat 18) Oom.dotU (Oom.dot (Int.negSucc 0) q1526 q776))) (q1606 : Oom.Miss true q637) => have q1608 := (fun
     (q1607 : Oom.Miss false q1595) => q1593 q1607 :); have q1628 := (fun (q1609 : Oom.Holds false q1595) => have q1613 := (Oom.fuse_pos _ _ _ _ _ _ q1612 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1602 q1609 :); have q1617 := (Oom.fuse_pos _ _ _ _ _ _ q1616 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1604 q1609 :);
     have q1622 := (Oom.fuse_pos _ _ _ _ _ _ q1621 rfl rfl rfl true _ q1605 q1609 :); have q1627 := (Oom.fuse_pos _ _ _ _ _ _ q1626 rfl rfl rfl true _ q1606 q1609 :); (q1596 q1601 q1613 q1603 q1617 q1622 q1627 :) :);
     (Oom.pivot _ _ q1608 q1628 :)
   have q1630 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 32 :)) _ (@Eq.refl ℕ 32) (@Eq.refl Bool true)
   have q1631 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 32)
   have q1632 := Oom.fuse_right _ _ _ _ _ _ q1631 q220 (Int.negSucc 31) (Int.ofNat 1) rfl
   have q1633 := Oom.fuse_left _ _ _ _ _ _ q1632 q252 (Int.negSucc 31) (Int.negSucc 0) rfl
   have q1634 := Oom.fuse_cancel _ _ _ _ _ _ q1633 q1594 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1635 := Oom.fuse_both _ _ _ _ _ _ q1634 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1636 := Oom.fuse_neg _ _ _ _ _ _ q1635 rfl rfl rfl false false q346
   have q1637 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1594 (Oom.dot (Int.negSucc 31) q252 Oom.dotZ)))) _ q1630 q1636
   let q1639 := Oom.L (Level.volume l * c.s ^ 32)
   let q1640 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1639 q1598)
   let q1642 := Oom.dot (Int.negSucc 0) q1639 Oom.dotZ
   let q1643 := Oom.dot (Int.negSucc 0) q1526 (Oom.dot (Int.ofNat 1) q1492 q1599)
   let q1644 := Oom.dot (Int.ofNat 1) q1492 (Oom.dot (Int.ofNat 2) q220 Oom.dotZ)
   have q1654 := Oom.fuse_right _ _ _ _ _ _ q113 q1492 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1655 := Oom.fuse_right _ _ _ _ _ _ q1654 q1594 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1656 := Oom.fuse_cancel _ _ _ _ _ _ q1655 q1639 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1657 := Oom.fuse_both _ _ _ _ _ _ q1656 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q1659 := Oom.fuse_left _ _ _ _ _ _ q113 q220 (Int.negSucc 104) (Int.negSucc 104) rfl
   have q1660 := Oom.fuse_cancel _ _ _ _ _ _ q1659 q1492 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1661 := Oom.fuse_left _ _ _ _ _ _ q1660 q1526 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1662 := Oom.fuse_right _ _ _ _ _ _ q1661 q1594 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1663 := Oom.fuse_cancel _ _ _ _ _ _ q1662 q1639 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1664 := Oom.fuse_both _ _ _ _ _ _ q1663 Oom.dotU (Int.ofNat 18) (Int.ofNat 0) (Int.ofNat 18) rfl
   have q1666 := Oom.fuse_left _ _ _ _ _ _ q113 q220 (Int.ofNat 2) (Int.ofNat 2) rfl
   have q1667 := Oom.fuse_cancel _ _ _ _ _ _ q1666 q1492 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1668 := Oom.fuse_right _ _ _ _ _ _ q1667 q1594 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1669 := Oom.fuse_cancel _ _ _ _ _ _ q1668 q1639 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1670 := Oom.fuse_both _ _ _ _ _ _ q1669 Oom.dotU (Int.ofNat 76) (Int.ofNat 0) (Int.ofNat 76) rfl
   have q1673 := fun (q1638 : Oom.Miss false q1640 → Oom.Miss false q1495 → Oom.Miss false q1597 → False) (q1641 : Oom.Miss true q1527 → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q1642) → Oom.Miss true (Oom.dot (Int.ofNat 18) Oom.dotU
     (Oom.dot (Int.negSucc 0) q1639 q1643)) → Oom.Miss true (Oom.dot (Int.ofNat 76) Oom.dotU (Oom.dot (Int.negSucc 0) q1639 q1644)) → False) (q1645 : Oom.Miss false q1495) (q1646 : Oom.Miss false q1597) (q1647 : Oom.Miss true q1527)
     (q1648 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q1598)) (q1649 : Oom.Miss true (Oom.dot (Int.ofNat 18) Oom.dotU (Oom.dot (Int.negSucc 0) q1594 q1600))) (q1650 : Oom.Miss true (Oom.dot (Int.ofNat 76) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1594 (Oom.dot (Int.ofNat 2) q220 Oom.dotZ)))) => have q1652 := (fun (q1651 : Oom.Miss false q1640) => q1638 q1651 q1645 q1646 :); have q1672 := (fun (q1653 : Oom.Holds false q1640) =>
     have q1658 := (Oom.fuse_pos _ _ _ _ _ _ q1657 rfl rfl rfl true _ q1648 q1653 :); have q1665 := (Oom.fuse_pos _ _ _ _ _ _ q1664 rfl rfl rfl true _ q1649 q1653 :);
     have q1671 := (Oom.fuse_pos _ _ _ _ _ _ q1670 rfl rfl rfl true _ q1650 q1653 :); (q1641 q1647 q1658 q1665 q1671 :) :); (Oom.pivot _ _ q1652 q1672 :)
   have q1678 := fun (q1674 : Oom.Miss false q1640) (q1675 : Oom.Miss false q1495) (q1676 : Oom.Miss false q1597) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1639 _ q1598 _
     (@Oom.Order.step _ _ q1492 q1594 _ _ rfl) rfl) q1674) q1675 q1676
   let q1680 := Oom.L (Level.cost l)
   let q1681 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1680 q1642)
   let q1683 := Oom.dot (Int.negSucc 0) q1680 Oom.dotZ
   let q1684 := Oom.dot (Int.ofNat 17) Oom.dotU q1683
   let q1685 := Oom.dot (Int.ofNat 18) Oom.dotU (Oom.dot (Int.negSucc 0) q1680 q1643)
   let q1686 := Oom.dot (Int.ofNat 76) Oom.dotU (Oom.dot (Int.negSucc 0) q1680 q1644)
   have q1694 := Oom.fuse_right _ _ _ _ _ _ q113 q1639 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1695 := Oom.fuse_cancel _ _ _ _ _ _ q1694 q1680 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1696 := Oom.fuse_both _ _ _ _ _ _ q1695 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q1698 := Oom.fuse_left _ _ _ _ _ _ q1659 q1492 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1699 := Oom.fuse_left _ _ _ _ _ _ q1698 q1526 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1700 := Oom.fuse_right _ _ _ _ _ _ q1699 q1639 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1701 := Oom.fuse_cancel _ _ _ _ _ _ q1700 q1680 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1702 := Oom.fuse_both _ _ _ _ _ _ q1701 Oom.dotU (Int.ofNat 18) (Int.ofNat 0) (Int.ofNat 18) rfl
   have q1704 := Oom.fuse_left _ _ _ _ _ _ q1666 q1492 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1705 := Oom.fuse_right _ _ _ _ _ _ q1704 q1639 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1706 := Oom.fuse_cancel _ _ _ _ _ _ q1705 q1680 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1707 := Oom.fuse_both _ _ _ _ _ _ q1706 Oom.dotU (Int.ofNat 76) (Int.ofNat 0) (Int.ofNat 76) (@Eq.refl ℤ (Int.ofNat 76))
   have q1710 := fun (q1679 : Oom.Miss false q1681 → False) (q1682 : Oom.Miss true q1527 → Oom.Miss true q1684 → Oom.Miss true q1685 → Oom.Miss true q1686 → False) (q1687 : Oom.Miss true q1527) (q1688 : Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q1642)) (q1689 : Oom.Miss true (Oom.dot (Int.ofNat 18) Oom.dotU (Oom.dot (Int.negSucc 0) q1639 q1643))) (q1690 : Oom.Miss true (Oom.dot (Int.ofNat 76) Oom.dotU (Oom.dot (Int.negSucc 0) q1639 q1644))) =>
     have q1692 := (fun (q1691 : Oom.Miss false q1681) => q1679 q1691 :); have q1709 := (fun (q1693 : Oom.Holds false q1681) => have q1697 := (Oom.fuse_pos _ _ _ _ _ _ q1696 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q1688 q1693 :); have q1703 := (Oom.fuse_pos _ _ _ _ _ _ q1702 rfl rfl rfl true _ q1689 q1693 :); have q1708 := (Oom.fuse_pos _ _ _ _ _ _ q1707 rfl rfl rfl true _ q1690 q1693 :);
     (q1682 q1687 q1697 q1703 q1708 :) :); (Oom.pivot _ _ q1692 q1709 :)
   have q1713 := fun (q1711 : Oom.Miss false q1681) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1639 q1680 _ q1642 rfl) q1711)
   have q1725 := fun (q1714 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 0) Oom.dotZ)) → False) (q1715 : Oom.Miss true q1527 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 0) Oom.dotZ)) → Oom.Miss true q1684 → Oom.Miss true q1685 → Oom.Miss true q1686 → False) (q1716 : Oom.Miss true q1527) (q1717 : Oom.Miss true q1684) (q1718 : Oom.Miss true q1685) (q1719 : Oom.Miss true q1686) =>
     have q1721 := (fun (q1720 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 0) Oom.dotZ))) => q1714 q1720 :); have q1724 := (fun (q1722 : Oom.Holds false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L 0) Oom.dotZ))) => q1715 q1716 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q113 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1722) q1717 q1718 q1719 :); (Oom.pivot _ _ q1721 q1724 :)
   let q1727 := Oom.L (Level.hop l)
   let q1728 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1727 q1600)
   let q1730 := Oom.dot (Int.ofNat 1) q1526 q1011
   let q1731 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1727 q1730)
   have q1740 := Oom.fuse_cancel _ _ _ _ _ _ q113 q220 (Int.ofNat 105) (Int.negSucc 104) rfl
   have q1741 := Oom.fuse_cancel _ _ _ _ _ _ q1740 q1526 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1742 := Oom.fuse_cancel _ _ _ _ _ _ q1741 q1727 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1743 := Oom.fuse_both _ _ _ _ _ _ q1742 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1746 := fun (q1726 : Oom.Miss false q1728 → False) (q1729 : Oom.Miss true q1731 → Oom.Miss true q1527 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 0) Oom.dotZ)) → Oom.Miss true q1684 → Oom.Miss true q1685 → Oom.Miss true q1686 → False) (q1732 : Oom.Miss true q1527) (q1733 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))
     (q1734 : Oom.Miss true q1684) (q1735 : Oom.Miss true q1685) (q1736 : Oom.Miss true q1686) => have q1738 := (fun (q1737 : Oom.Miss false q1728) => q1726 q1737 :); have q1745 := (fun (q1739 : Oom.Holds false q1728) =>
     have q1744 := (Oom.fuse_pos _ _ _ _ _ _ q1743 rfl rfl rfl true _ Oom.miss_zero q1739 :); (q1729 q1744 q1732 q1733 q1734 q1735 q1736 :) :); (Oom.pivot _ _ q1738 q1745 :)
   let q1748 := Oom.L (Level.n l * Level.w l)
   have q1749 := Oom.eq_le _ (Level.hop l) (@Eq.refl ℕ (Level.n l * Level.w l))
   have q1751 := fun (q1747 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1727 (Oom.dot (Int.negSucc 0) q1748 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q1749 (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q1748 q1727 _ _ rfl) q1747)
   have q1752 := Oom.fuse_right _ _ _ _ _ _ q125 q220 (Int.negSucc 104) (Int.ofNat 105) rfl
   have q1753 := Oom.fuse_right _ _ _ _ _ _ q1752 q1526 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1754 := Oom.fuse_left _ _ _ _ _ _ q1753 q1748 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1755 := Oom.fuse_cancel _ _ _ _ _ _ q1754 q1727 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1756 := Oom.fuse_both _ _ _ _ _ _ q1755 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q1758 := Oom.L (Level.w l)
   let q1759 := Oom.L (Level.n l)
   have q1763 := fun (q1757 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1748 (Oom.dot (Int.negSucc 0) q1758 (Oom.dot (Int.negSucc 0) q1759 Oom.dotZ))))) (q1760 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q1759 Oom.dotZ))) (q1761 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1758 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1748 _ _ _
     (@Oom.Order.step _ _ q1759 q1758 _ _ rfl) rfl) q1757) q1760 q1761
   have q1764 := Oom.fuse_left _ _ _ _ _ _ q1753 q1759 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1765 := Oom.fuse_left _ _ _ _ _ _ q1764 q1758 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1766 := Oom.fuse_cancel _ _ _ _ _ _ q1765 q1748 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1767 := Oom.fuse_both _ _ _ _ _ _ q1766 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1768 := Oom.fuse_left _ _ _ _ _ _ q1740 q1526 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1769 := Oom.fuse_left _ _ _ _ _ _ q1768 q1759 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1770 := Oom.fuse_cancel _ _ _ _ _ _ q1769 q1758 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1771 := Oom.fuse_both _ _ _ _ _ _ q1770 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q1773 := Oom.L (2 ^ l.d)
   have q1775 := fun (q1772 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1759 (Oom.dot (Int.negSucc 0) q1773 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ (Level.n l) (@Eq.refl ℕ (2 ^ l.d :)))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1773 q1759 _ _ rfl) q1772)
   have q1776 := Oom.fuse_right _ _ _ _ _ _ q125 q1526 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1777 := Oom.fuse_left _ _ _ _ _ _ q1776 q1773 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1778 := Oom.fuse_cancel _ _ _ _ _ _ q1777 q1759 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1779 := Oom.fuse_both _ _ _ _ _ _ q1778 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1780 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ l.d :))
   have q1783 := fun (q1781 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1565 (Oom.dot (Int.negSucc 0) (Oom.V c.s) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ short))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q1565 _ _ rfl) q1781)
   let q1785 := Oom.dot (Int.negSucc 0) q1526 Oom.dotZ
   have q1787 := fun (q1784 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.s) q1785))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q1526 _ _ q1785 rfl) q1784)
   have q1788 := Oom.fuse_cancel _ _ _ _ _ _ q113 q1526 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1789 := Oom.fuse_cancel _ _ _ _ _ _ q1788 (Oom.V c.s) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1790 := Oom.fuse_both _ _ _ _ _ _ q1789 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1791 := Oom.fuse_pos _ _ _ _ _ _ q1790 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1787)
   have q1792 := Oom.fuse_left _ _ _ _ _ _ q1776 (Oom.V c.s) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1793 := Oom.fuse_cancel _ _ _ _ _ _ q1792 q1565 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1794 := Oom.fuse_both _ _ _ _ _ _ q1793 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1795 := Oom.fuse_neg _ _ _ _ _ _ q1794 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1791
   have q1796 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1783 q1795)
   have q1797 := Oom.fuse_cancel _ _ _ _ _ _ q1788 q1565 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1798 := Oom.fuse_both _ _ _ _ _ _ q1797 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1799 := Oom.fuse_pos _ _ _ _ _ _ q1798 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1796
   have q1800 := Oom.fuse_left _ _ _ _ _ _ q1776 q1565 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1801 := Oom.fuse_cancel _ _ _ _ _ _ q1800 q1773 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1802 := Oom.fuse_both _ _ _ _ _ _ q1801 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1803 := Oom.fuse_neg _ _ _ _ _ _ q1802 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1799
   have q1804 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1773 (Oom.dot (Int.negSucc 0) q1565 Oom.dotZ)))) _ q1780 q1803
   have q1805 := Oom.fuse_cancel _ _ _ _ _ _ q1788 q1773 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1806 := Oom.fuse_both _ _ _ _ _ _ q1805 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1807 := Oom.fuse_pos _ _ _ _ _ _ q1806 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1804)
   have q1808 := Oom.fuse_neg _ _ _ _ _ _ q1779 rfl rfl rfl false false q1807
   have q1809 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1775 q1808)
   have q1810 := Oom.fuse_cancel _ _ _ _ _ _ q1788 q1759 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1811 := Oom.fuse_both _ _ _ _ _ _ q1810 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1812 := Oom.fuse_pos _ _ _ _ _ _ q1811 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1809
   let q1814 := Oom.L (l.d * c.s ^ shield 104)
   let q1815 := Oom.dot (Int.negSucc 0) q1814 Oom.dotZ
   have q1817 := fun (q1813 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1758 q1815))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1814 q1758 _ q1815 rfl) q1813)
   let q1819 := Oom.L (c.s ^ shield 104)
   let q1822 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1819 Oom.dotZ)
   have q1824 := fun (q1818 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1814 (Oom.dot (Int.negSucc 0) q1819 q340)))) (q1820 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q340))
     (q1821 : Oom.Miss false q1822) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1814 _ _ _ (@Oom.Order.step _ _ q220 q1819 _ q340 rfl) rfl) q1818) q1820 q1821
   have q1825 := Oom.fuse_both _ _ _ _ _ _ q125 q220 (Int.negSucc 0) (Int.negSucc 104) (Int.ofNat 104) rfl
   have q1826 := Oom.fuse_left _ _ _ _ _ _ q1825 q1819 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1827 := Oom.fuse_cancel _ _ _ _ _ _ q1826 q1814 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1828 := Oom.fuse_both _ _ _ _ _ _ q1827 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1829 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ shield 104 :)) _ (shield_eq 104) (@Eq.refl Bool true)
   have q1830 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 104)
   have q1831 := Oom.fuse_right _ _ _ _ _ _ q1830 q220 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q1832 := Oom.fuse_left _ _ _ _ _ _ q1831 q252 (Int.negSucc 103) (Int.negSucc 0) rfl
   have q1833 := Oom.fuse_cancel _ _ _ _ _ _ q1832 q1819 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1834 := Oom.fuse_both _ _ _ _ _ _ q1833 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1835 := Oom.fuse_neg _ _ _ _ _ _ q1834 rfl rfl rfl false false q346
   have q1836 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1819 (Oom.dot (Int.negSucc 103) q252 Oom.dotZ)))) _ q1829 q1835
   have q1837 := Oom.fuse_cancel _ _ _ _ _ _ q113 q220 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q1838 := Oom.fuse_cancel _ _ _ _ _ _ q1837 q1819 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1839 := Oom.fuse_both _ _ _ _ _ _ q1838 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1840 := Oom.fuse_pos _ _ _ _ _ _ q1839 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1836)
   have q1841 := Oom.fuse_neg _ _ _ _ _ _ q1828 rfl rfl rfl false false q1840
   have q1842 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000060)
   have q1843 := Oom.fuse_cancel _ _ _ _ _ _ q1842 q220 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1844 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000059)
   have q1845 := Oom.fuse_both _ _ _ _ _ _ q1843 Oom.dotU (Int.negSucc 0) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058) (Int.negSucc 0) q1844
   have q1846 := Oom.fuse_pos _ _ _ _ _ _ q1845 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1282
   let q1847 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1814 q1599)
   have q1848 := Oom.FM.Forward.constImp (Oom.Miss false q1847) _ q1846
   have q1849 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104) (Int.ofNat 416000000000000000000000000000000000000000000000000000000000000000000006137)
   have q1850 := Oom.fuse_cancel _ _ _ _ _ _ q1849 q220 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1851 := @Eq.refl ℤ (Int.negSucc 416000000000000000000000000000000000000000000000000000000000000000000006136)
   have q1852 := Oom.fuse_both _ _ _ _ _ _ q1850 Oom.dotU (Int.negSucc 0) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058) (Int.negSucc 0) q1851
   have q1853 := Oom.fuse_pos _ _ _ _ _ _ q1852 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1282
   have q1854 := Oom.fuse_right _ _ _ _ _ _ q113 q220 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1855 := Oom.fuse_cancel _ _ _ _ _ _ q1854 q1819 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1856 := Oom.fuse_both _ _ _ _ _ _ q1855 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1857 := Oom.fuse_pos _ _ _ _ _ _ q1856 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1853 (Oom.FM.Forward.toHolds _ _ q1836)
   have q1858 := Oom.FM.Forward.constImp (Oom.Miss false q1847) _ q1857
   have q1859 := Oom.FM.Forward.lift3 _ _ _ _ q1824 q1841 q1848 q1858
   have q1860 := Oom.fuse_cancel _ _ _ _ _ _ q1740 q1814 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1861 := Oom.fuse_both _ _ _ _ _ _ q1860 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1862 := Oom.fuse_pos _ _ _ _ _ _ q1861 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1859)
   have q1863 := Oom.fuse_left _ _ _ _ _ _ q1752 q1814 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1864 := Oom.fuse_cancel _ _ _ _ _ _ q1863 q1758 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1865 := Oom.fuse_both _ _ _ _ _ _ q1864 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1866 := Oom.fuse_neg _ _ _ _ _ _ q1865 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1862
   have q1867 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1817 q1866)
   have q1868 := Oom.fuse_pos _ _ _ _ _ _ q1771 rfl rfl rfl true _ q1812 q1867
   have q1869 := Oom.fuse_neg _ _ _ _ _ _ q1767 rfl rfl rfl false false q1868
   have q1870 := Oom.fuse_right _ _ _ _ _ _ q113 q1526 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1871 := Oom.fuse_cancel _ _ _ _ _ _ q1870 q1759 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1872 := Oom.fuse_both _ _ _ _ _ _ q1871 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1873 := Oom.fuse_both _ _ _ _ _ _ q1586 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1874 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor (2 ^ c.S :))
   have q1875 := Oom.fuse_pos _ _ _ _ _ _ q1873 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1874
   have q1876 := Oom.fuse_pos _ _ _ _ _ _ q1872 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1875 q1809
   let q1877 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1748 q1600)
   have q1878 := Oom.FM.Forward.constImp (Oom.Miss false q1877) _ q1876
   have q1879 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105) (Int.ofNat 420000000000000000000000000000000000000000000000000000000000000000000006196)
   have q1880 := Oom.fuse_cancel _ _ _ _ _ _ q1879 q220 (Int.negSucc 104) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1881 := @Eq.refl ℤ (Int.negSucc 420000000000000000000000000000000000000000000000000000000000000000000006195)
   have q1882 := Oom.fuse_both _ _ _ _ _ _ q1880 Oom.dotU (Int.negSucc 0) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058) (Int.negSucc 0) q1881
   have q1883 := Oom.fuse_pos _ _ _ _ _ _ q1882 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1282
   have q1884 := Oom.fuse_right _ _ _ _ _ _ q113 q220 (Int.negSucc 104) (Int.negSucc 104) rfl
   have q1885 := Oom.fuse_cancel _ _ _ _ _ _ q1884 q1758 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1886 := Oom.fuse_both _ _ _ _ _ _ q1885 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1887 := Oom.fuse_pos _ _ _ _ _ _ q1886 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1883 q1867
   have q1888 := Oom.FM.Forward.constImp (Oom.Miss false q1877) _ q1887
   have q1889 := Oom.FM.Forward.lift3 _ _ _ _ q1763 q1869 q1878 q1888
   have q1890 := Oom.fuse_cancel _ _ _ _ _ _ q1741 q1748 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1891 := Oom.fuse_both _ _ _ _ _ _ q1890 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1892 := Oom.fuse_pos _ _ _ _ _ _ q1891 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1889)
   have q1893 := Oom.fuse_neg _ _ _ _ _ _ q1756 rfl rfl rfl false false q1892
   let q1895 := Oom.L (Level.volume l / Level.hop l)
   let q1896 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1895 (Oom.dot (Int.negSucc 0) q1727 (Oom.dot (Int.ofNat 1) q1492 Oom.dotZ)))
   let q1897 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1895 Oom.dotZ)
   let q1899 := Oom.dot (Int.ofNat 1) q1526 (Oom.dot (Int.ofNat 107) q220 Oom.dotZ)
   let q1900 := Oom.dot (Int.negSucc 0) q1680 q1899
   let q1908 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1895 q1643)
   have q1909 := Oom.fuse_cancel _ _ _ _ _ _ q1752 q1492 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1910 := Oom.fuse_right _ _ _ _ _ _ q1909 q1526 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1911 := Oom.fuse_left _ _ _ _ _ _ q1910 q1727 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1912 := Oom.fuse_cancel _ _ _ _ _ _ q1911 q1895 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1913 := Oom.fuse_both _ _ _ _ _ _ q1912 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1915 := Oom.fuse_right _ _ _ _ _ _ q1752 q1492 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1916 := Oom.fuse_right _ _ _ _ _ _ q1915 q1526 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1917 := Oom.fuse_cancel _ _ _ _ _ _ q1916 q1895 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1918 := Oom.fuse_both _ _ _ _ _ _ q1917 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1922 := Oom.fuse_right _ _ _ _ _ _ q1884 q1492 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1923 := Oom.fuse_right _ _ _ _ _ _ q1922 q1526 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1924 := Oom.fuse_left _ _ _ _ _ _ q1923 q1680 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1925 := Oom.fuse_cancel _ _ _ _ _ _ q1924 q1895 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1926 := Oom.fuse_both _ _ _ _ _ _ q1925 Oom.dotU (Int.ofNat 18) (Int.ofNat 0) (Int.ofNat 18) rfl
   have q1928 := Oom.fuse_both _ _ _ _ _ _ q113 q220 (Int.ofNat 107) (Int.negSucc 104) (Int.ofNat 2) rfl
   have q1929 := Oom.fuse_right _ _ _ _ _ _ q1928 q1492 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1930 := Oom.fuse_cancel _ _ _ _ _ _ q1929 q1526 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1931 := Oom.fuse_left _ _ _ _ _ _ q1930 q1680 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1932 := Oom.fuse_cancel _ _ _ _ _ _ q1931 q1895 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1933 := Oom.fuse_both _ _ _ _ _ _ q1932 Oom.dotU (Int.ofNat 76) (Int.ofNat 0) (Int.ofNat 76) rfl
   have q1936 := fun (q1894 : Oom.Miss false q1896 → Oom.Miss false q1897 → False) (q1898 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)) → Oom.Miss true q1684 → Oom.Miss true (Oom.dot
     (Int.ofNat 18) Oom.dotU (Oom.dot (Int.ofNat 1) q1895 q1683)) → Oom.Miss true (Oom.dot (Int.ofNat 76) Oom.dotU (Oom.dot (Int.ofNat 1) q1895 q1900)) → False) (q1901 : Oom.Miss true q1731) (q1902 : Oom.Miss true q1527)
     (q1903 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ))) (q1904 : Oom.Miss true q1684) (q1905 : Oom.Miss true q1685) (q1906 : Oom.Miss true q1686) => have q1920 := (fun
     (q1907 : Oom.Miss false q1908) => have q1914 := (Oom.fuse_neg (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) q1896 q1908 q1731 q1913 rfl rfl rfl false false q1901 q1907 :); have q1919 := (Oom.fuse_neg (Int.ofNat 1) (Int.negSucc 0)
     (Int.ofNat 1) q1897 q1908 q1527 q1918 rfl rfl rfl false false q1902 q1907 :); (q1894 q1914 q1919 :) :); have q1935 := (fun (q1921 : Oom.Holds false q1908) =>
     have q1927 := (Oom.fuse_pos _ _ _ _ _ _ q1926 rfl rfl rfl true _ q1905 q1921 :); have q1934 := (Oom.fuse_pos _ _ _ _ _ _ q1933 rfl rfl rfl true _ q1906 q1921 :); (q1898 q1903 q1904 q1927 q1934 :) :); (Oom.pivot _ _ q1920 q1935 :)
   have q1939 := Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (Level.volume l / Level.hop l))
   have q1941 := fun (q1937 : Oom.Miss false q1896) (q1938 : Oom.Miss false q1897) => And.left q1939 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1895 _ _ _ (@Oom.Order.step _ _ q1492 q1727 _ _ rfl) rfl) q1937) q1938
   let q1943 := Oom.L q2
   let q1944 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1943 (Oom.dot (Int.ofNat 1) q1895 Oom.dotZ))
   have q1953 := Oom.fuse_left _ _ _ _ _ _ q113 q1680 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1954 := Oom.fuse_right _ _ _ _ _ _ q1953 q1895 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1955 := Oom.fuse_cancel _ _ _ _ _ _ q1954 q1943 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1956 := Oom.fuse_both _ _ _ _ _ _ q1955 Oom.dotU (Int.ofNat 18) (Int.ofNat 0) (Int.ofNat 18) (@Eq.refl ℤ (Int.ofNat 18))
   have q1958 := Oom.fuse_left _ _ _ _ _ _ q113 q220 (Int.ofNat 107) (Int.ofNat 107) rfl
   have q1959 := Oom.fuse_left _ _ _ _ _ _ q1958 q1526 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1960 := Oom.fuse_left _ _ _ _ _ _ q1959 q1680 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1961 := Oom.fuse_right _ _ _ _ _ _ q1960 q1895 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1962 := Oom.fuse_cancel _ _ _ _ _ _ q1961 q1943 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1963 := Oom.fuse_both _ _ _ _ _ _ q1962 Oom.dotU (Int.ofNat 76) (Int.ofNat 0) (Int.ofNat 76) rfl
   have q1966 := fun (q1942 : Oom.Miss false q1944 → False) (q1945 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)) → Oom.Miss true q1684 → Oom.Miss true (Oom.dot (Int.ofNat 18) Oom.dotU (Oom.dot
     (Int.ofNat 1) q1943 q1683)) → Oom.Miss true (Oom.dot (Int.ofNat 76) Oom.dotU (Oom.dot (Int.ofNat 1) q1943 q1900)) → False) (q1946 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))
     (q1947 : Oom.Miss true q1684) (q1948 : Oom.Miss true (Oom.dot (Int.ofNat 18) Oom.dotU (Oom.dot (Int.ofNat 1) q1895 q1683))) (q1949 : Oom.Miss true (Oom.dot (Int.ofNat 76) Oom.dotU (Oom.dot (Int.ofNat 1) q1895 q1900))) =>
     have q1951 := (fun (q1950 : Oom.Miss false q1944) => q1942 q1950 :); have q1965 := (fun (q1952 : Oom.Holds false q1944) => have q1957 := (Oom.fuse_pos _ _ _ _ _ _ q1956 rfl rfl rfl true _ q1948 q1952 :);
     have q1964 := (Oom.fuse_pos _ _ _ _ _ _ q1963 rfl rfl rfl true _ q1949 q1952 :); (q1945 q1946 q1947 q1957 q1964 :) :); (Oom.pivot _ _ q1951 q1965 :)
   have q1967 := Oom.eq_le q2 _ (@Eq.refl ℕ (Level.volume l / Level.hop l))
   let q1969 := Oom.L (Nat.card (Fin q2))
   let q1970 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1969 (Oom.dot (Int.ofNat 1) q1943 Oom.dotZ))
   let q1972 := Oom.dot (Int.ofNat 1) q1969 q1683
   let q1973 := Oom.dot (Int.ofNat 18) Oom.dotU q1972
   have q1981 := Oom.fuse_right _ _ _ _ _ _ q1953 q1943 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1982 := Oom.fuse_cancel _ _ _ _ _ _ q1981 q1969 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1983 := Oom.fuse_both _ _ _ _ _ _ q1982 Oom.dotU (Int.ofNat 18) (Int.ofNat 0) (Int.ofNat 18) (@Eq.refl ℤ (Int.ofNat 18))
   have q1985 := Oom.fuse_right _ _ _ _ _ _ q1960 q1943 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1986 := Oom.fuse_cancel _ _ _ _ _ _ q1985 q1969 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1987 := Oom.fuse_both _ _ _ _ _ _ q1986 Oom.dotU (Int.ofNat 76) (Int.ofNat 0) (Int.ofNat 76) (@Eq.refl ℤ (Int.ofNat 76))
   have q1990 := fun (q1968 : Oom.Miss false q1970 → False) (q1971 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)) → Oom.Miss true q1684 → Oom.Miss true q1973 → Oom.Miss true (Oom.dot
     (Int.ofNat 76) Oom.dotU (Oom.dot (Int.ofNat 1) q1969 q1900)) → False) (q1974 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ))) (q1975 : Oom.Miss true q1684) (q1976 : Oom.Miss true (Oom.dot
     (Int.ofNat 18) Oom.dotU (Oom.dot (Int.ofNat 1) q1943 q1683))) (q1977 : Oom.Miss true (Oom.dot (Int.ofNat 76) Oom.dotU (Oom.dot (Int.ofNat 1) q1943 q1900))) => have q1979 := (fun (q1978 : Oom.Miss false q1970) => q1968 q1978 :);
     have q1989 := (fun (q1980 : Oom.Holds false q1970) => have q1984 := (Oom.fuse_pos _ _ _ _ _ _ q1983 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1976 q1980 :); have q1988 := (Oom.fuse_pos _ _ _ _ _ _ q1987
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1977 q1980 :); (q1971 q1974 q1975 q1984 q1988 :) :); (Oom.pivot _ _ q1979 q1989 :)
   have q1991 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q2))
   let q1993 := peak fun (i : Fin q2) => q30
   let q1994 := Oom.L q1993
   let q1995 := Oom.dot (Int.ofNat 74) Oom.dotU (Oom.dot (Int.negSucc 0) q1994 q1899)
   have q2004 := Oom.fuse_right _ _ _ _ _ _ q113 q220 (Int.ofNat 107) (Int.ofNat 107) rfl
   have q2005 := Oom.fuse_right _ _ _ _ _ _ q2004 q1526 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2006 := Oom.fuse_left _ _ _ _ _ _ q2005 q1680 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2007 := Oom.fuse_left _ _ _ _ _ _ q2006 q1969 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2008 := Oom.fuse_cancel _ _ _ _ _ _ q2007 q1994 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2009 := Oom.fuse_both _ _ _ _ _ _ q2008 Oom.dotU (Int.ofNat 2) (Int.ofNat 74) (Int.ofNat 76) rfl
   have q2012 := fun (q1992 : Oom.Miss false q1995 → False) (q1996 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)) → Oom.Miss true q1684 → Oom.Miss true q1973 → Oom.Miss true (Oom.dot
     (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1994 q1972)) → False) (q1997 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ))) (q1998 : Oom.Miss true q1684) (q1999 : Oom.Miss true q1973)
     (q2000 : Oom.Miss true (Oom.dot (Int.ofNat 76) Oom.dotU (Oom.dot (Int.ofNat 1) q1969 q1900))) => have q2002 := (fun (q2001 : Oom.Miss false q1995) => q1992 q2001 :); have q2011 := (fun (q2003 : Oom.Holds false q1995) =>
     have q2010 := (Oom.fuse_pos _ _ _ _ _ _ q2009 rfl rfl rfl true _ q2000 q2003 :); (q1996 q1997 q1998 q1999 q2010 :) :); (Oom.pivot _ _ q2002 q2011 :)
   have q2014 := peak_le (fun (q2013 : Fin q2) => Nat.le_refl q30)
   have q2015 := Oom.fuse_right _ _ _ _ _ _ q125 q220 (Int.ofNat 107) (Int.negSucc 106) rfl
   have q2016 := Oom.fuse_right _ _ _ _ _ _ q2015 q1526 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q2017 := Oom.L q30
   have q2018 := Oom.fuse_left _ _ _ _ _ _ q2016 q2017 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2019 := Oom.fuse_cancel _ _ _ _ _ _ q2018 q1994 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2020 := Oom.fuse_both _ _ _ _ _ _ q2019 Oom.dotU (Int.ofNat 0) (Int.ofNat 74) (Int.negSucc 73) rfl
   have q2021 := Oom.fuse_cancel _ _ _ _ _ _ q113 q220 (Int.negSucc 106) (Int.ofNat 107) rfl
   have q2022 := Oom.fuse_cancel _ _ _ _ _ _ q2021 q1526 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2023 := Oom.fuse_cancel _ _ _ _ _ _ q2022 q2017 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2024 := Oom.fuse_both _ _ _ _ _ _ q2023 Oom.dotU (Int.negSucc 73) (Int.ofNat 74) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2025 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q30))
   have q2026 := Oom.fuse_both _ _ _ _ _ _ q113 q220 (Int.negSucc 106) (Int.ofNat 105) (Int.negSucc 1) rfl
   have q2027 := Oom.fuse_cancel _ _ _ _ _ _ q2026 q1526 (Int.negSucc 0) (Int.ofNat 1) rfl
   let q2028 := Oom.L q5
   have q2029 := Oom.fuse_cancel _ _ _ _ _ _ q2027 q2028 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2030 := Oom.fuse_both _ _ _ _ _ _ q2029 Oom.dotU (Int.negSucc 72) (Int.ofNat 4) (Int.negSucc 68) (@Eq.refl ℤ (Int.negSucc 68))
   have q2031 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 8000000000000000000000000000000000000000000000000000000000000000000000187)
   have q2032 := Oom.fuse_cancel _ _ _ _ _ _ q2031 q220 (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2033 := @Eq.refl ℤ (Int.negSucc 8000000000000000000000000000000000000000000000000000000000000000000000186)
   have q2034 := Oom.fuse_both _ _ _ _ _ _ q2032 Oom.dotU (Int.negSucc 68) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058) (Int.negSucc 0) q2033
   have q2035 := Oom.fuse_pos _ _ _ _ _ _ q2034 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1282
   have q2036 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q5))
   have q2037 := Oom.fuse_right _ _ _ _ _ _ q125 q220 (Int.ofNat 105) (Int.negSucc 104) rfl
   have q2038 := Oom.fuse_right _ _ _ _ _ _ q2037 q1526 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q2039 := Oom.L q4
   have q2040 := Oom.fuse_left _ _ _ _ _ _ q2038 q2039 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2041 := Oom.fuse_cancel _ _ _ _ _ _ q2040 q2028 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2042 := Oom.fuse_both _ _ _ _ _ _ q2041 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) rfl
   have q2043 := Oom.fuse_cancel _ _ _ _ _ _ q113 q220 (Int.negSucc 104) (Int.ofNat 105) rfl
   have q2044 := Oom.fuse_cancel _ _ _ _ _ _ q2043 q1526 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2045 := Oom.fuse_cancel _ _ _ _ _ _ q2044 q2039 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2046 := Oom.fuse_both _ _ _ _ _ _ q2045 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
   let q2048 := Oom.L (width (Call (Level.n l) (Level.w l)))
   have q2051 := fun (q2047 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2039 (Oom.dot (Int.ofNat 1) q2048 (Oom.dot (Int.ofNat 1) (Oom.L 4) Oom.dotZ))))) (q2049 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2039 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q4)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2039 _ _ _
     (@Oom.Order.step _ _ _ q2048 _ _ rfl) rfl) q2047) q2049
   have q2052 := Oom.fuse_left _ _ _ _ _ _ q2038 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2053 := Oom.fuse_left _ _ _ _ _ _ q2052 q2048 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2054 := Oom.fuse_cancel _ _ _ _ _ _ q2053 q2039 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2055 := Oom.fuse_both _ _ _ _ _ _ q2054 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q2056 := @Finite.of_fintype (Fin (Level.n l)) (Fin.fintype (Level.n l))
   have q2058 := fun (q2057 : Fin (Level.n l)) => @instFinitePinFin (Level.n l)
   have q2060 := @Finite.of_fintype (Fin (Level.w l)) (Fin.fintype (Level.w l))
   have q2062 := fun (q2061 : Fin (Level.w l)) => instFinitePinBool
   have q2063 := fun (q2059 : Fin (Level.n l)) => @instFinitePinForall _ _ _ q2060 q2062
   have q2064 := @instFinitePinProd _ _ _ _ (@instFinitePinForall _ _ _ q2056 q2063) (@instFinitePinForall _ _ _ q2056 q2063)
   have q2065 := @width_prod _ _ _ _ (@instFinitePinForall _ _ _ q2056 q2058) q2064
   let q2066 := width ((Fin (Level.n l) → Fin (Level.w l) → Bool) × (Fin (Level.n l) → Fin (Level.w l) → Bool))
   have q2067 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q15 + q2066))
   have q2068 := Oom.fuse_both _ _ _ _ _ _ q113 q220 (Int.negSucc 104) (Int.ofNat 1) (Int.negSucc 103) rfl
   have q2069 := Oom.fuse_cancel _ _ _ _ _ _ q2068 q1526 (Int.negSucc 0) (Int.ofNat 1) rfl
   let q2070 := Oom.L q15
   have q2071 := Oom.fuse_cancel _ _ _ _ _ _ q2069 q2070 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2072 := Oom.fuse_both _ _ _ _ _ _ q2071 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2073 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_pi _ _ _ q2056 q2058))
   have q2074 := Oom.fuse_right _ _ _ _ _ _ q125 q220 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2075 := Oom.fuse_right _ _ _ _ _ _ q2074 q1526 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q2076 := Oom.L (tally fun (i : Fin (Level.n l)) => q9)
   have q2077 := Oom.fuse_left _ _ _ _ _ _ q2075 q2076 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2078 := Oom.fuse_cancel _ _ _ _ _ _ q2077 q2070 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2079 := Oom.fuse_both _ _ _ _ _ _ q2078 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2080 := @Eq.refl ℕ (@Finset.sum (Fin (Level.n l)) ℕ _ (@Finset.univ (Fin (Level.n l)) (Fintype.ofFinite (Fin (Level.n l)))) (fun i => q9))
   have q2081 := Oom.eq_le (tally fun (i : Fin (Level.n l)) => q9) _ q2080
   let q2083 := Nat.card (Fin (Level.n l))
   let q2084 := Oom.L (q2083 * peak fun (i : Fin (Level.n l)) => q9)
   let q2085 := Oom.L (peak fun (i : Fin (Level.n l)) => q9)
   have q2088 := fun (q2082 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2084 (Oom.dot (Int.ofNat 1) q2085 (Oom.dot (Int.ofNat 1) (Oom.L q2083) Oom.dotZ))))) (q2086 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2084 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q2083 _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2084 _ _ _ (@Oom.Order.step _ _ _ q2085 _ _ rfl) rfl) q2082) q2086
   have q2089 := Oom.fuse_left _ _ _ _ _ _ q2075 (Oom.L q2083) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2090 := Oom.fuse_left _ _ _ _ _ _ q2089 q2085 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2091 := Oom.fuse_cancel _ _ _ _ _ _ q2090 q2084 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2092 := Oom.fuse_both _ _ _ _ _ _ q2091 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2093 := Oom.fuse_left _ _ _ _ _ _ q1194 q1526 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2094 := Oom.fuse_left _ _ _ _ _ _ q2093 (Oom.L q2083) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2095 := Oom.fuse_cancel _ _ _ _ _ _ q2094 q2085 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2096 := Oom.fuse_both _ _ _ _ _ _ q2095 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2097 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin (Level.n l)))
   have q2098 := Oom.Laws.L_leRow _ _ (Oom.eq_le (Level.n l) _ (@Eq.refl ℕ (2 ^ l.d :)))
   have q2099 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ l.d :))
   have q2100 := Oom.fuse_left _ _ _ _ _ _ q1582 q1565 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2101 := Oom.fuse_cancel _ _ _ _ _ _ q2100 q1773 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2102 := Oom.fuse_both _ _ _ _ _ _ q2101 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2103 := Oom.fuse_cancel _ _ _ _ _ _ q1586 q1565 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2104 := Oom.fuse_both _ _ _ _ _ _ q2103 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2105 := Oom.fuse_pos _ _ _ _ _ _ q2104 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1592)
   have q2106 := Oom.fuse_neg _ _ _ _ _ _ q2102 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2105
   have q2107 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1773 (Oom.dot (Int.ofNat 1) q1565 Oom.dotZ)))) _ q2099 q2106
   have q2108 := Oom.fuse_cancel _ _ _ _ _ _ q1586 q1773 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2109 := Oom.fuse_both _ _ _ _ _ _ q2108 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2110 := Oom.fuse_pos _ _ _ _ _ _ q2109 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2107)
   have q2111 := Oom.fuse_left _ _ _ _ _ _ q1582 q1773 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2112 := Oom.fuse_cancel _ _ _ _ _ _ q2111 q1759 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2113 := Oom.fuse_both _ _ _ _ _ _ q2112 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2114 := Oom.fuse_neg _ _ _ _ _ _ q2113 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2110
   have q2115 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1759 (Oom.dot (Int.ofNat 1) q1773 Oom.dotZ)))) _ q2098 q2114
   have q2116 := Oom.fuse_cancel _ _ _ _ _ _ q1586 q1759 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2117 := Oom.fuse_both _ _ _ _ _ _ q2116 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2118 := Oom.fuse_pos _ _ _ _ _ _ q2117 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2115)
   have q2119 := Oom.fuse_left _ _ _ _ _ _ q1582 q1759 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2120 := Oom.fuse_cancel _ _ _ _ _ _ q2119 (Oom.L q2083) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2121 := Oom.fuse_both _ _ _ _ _ _ q2120 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2122 := Oom.fuse_neg _ _ _ _ _ _ q2121 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2118
   have q2123 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2083) (Oom.dot (Int.ofNat 1) q1759 Oom.dotZ)))) _ q2097 q2122
   have q2124 := Oom.fuse_cancel _ _ _ _ _ _ q1586 (Oom.L q2083) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2125 := Oom.fuse_both _ _ _ _ _ _ q2124 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2126 := Oom.fuse_pos _ _ _ _ _ _ q2125 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2123)
   have q2128 := peak_le (fun (q2127 : Fin (Level.n l)) => Nat.le_refl q9)
   have q2129 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin (Level.n l)))
   have q2130 := Oom.Push.cLog _ _ (Oom.eq_le (Level.n l) _ (@Eq.refl ℕ (2 ^ l.d :)))
   have q2131 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two l.d))
   have q2132 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (2 ^ l.d))) q238) :) q2131
   have q2133 := Oom.fuse_cancel _ _ _ _ _ _ q1194 (Oom.L (Nat.clog 2 (2 ^ l.d)) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2134 := Oom.fuse_both _ _ _ _ _ _ q2133 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2135 := Oom.fuse_pos _ _ _ _ _ _ q2134 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2132
   have q2136 := Oom.fuse_left _ _ _ _ _ _ q2074 (Oom.L (Nat.clog 2 (2 ^ l.d)) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2137 := Oom.fuse_cancel _ _ _ _ _ _ q2136 (Oom.L (Nat.clog 2 (Level.n l))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2138 := Oom.fuse_both _ _ _ _ _ _ q2137 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2139 := Oom.fuse_neg _ _ _ _ _ _ q2138 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2135
   have q2140 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (Level.n l))) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (2 ^ l.d))) Oom.dotZ))) :) _
     (Oom.Laws.L_leRow _ _ q2130) q2139
   have q2141 := Oom.fuse_cancel _ _ _ _ _ _ q1194 (Oom.L (Nat.clog 2 (Level.n l))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2142 := Oom.fuse_both _ _ _ _ _ _ q2141 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2143 := Oom.fuse_pos _ _ _ _ _ _ q2142 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2140)
   have q2144 := Oom.fuse_left _ _ _ _ _ _ q2074 (Oom.L (Nat.clog 2 (Level.n l))) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q2145 := Oom.L q9
   have q2146 := Oom.fuse_cancel _ _ _ _ _ _ q2144 q2145 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2147 := Oom.fuse_both _ _ _ _ _ _ q2146 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2148 := Oom.fuse_neg _ _ _ _ _ _ q2147 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2143
   let q2149 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (Level.n l))) Oom.dotZ
   have q2150 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2145 q2149))) _ q2129 q2148
   have q2151 := Oom.fuse_cancel _ _ _ _ _ _ q1194 q2145 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2152 := Oom.fuse_both _ _ _ _ _ _ q2151 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2153 := Oom.fuse_pos _ _ _ _ _ _ q2152 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2150)
   have q2154 := Oom.fuse_left _ _ _ _ _ _ q2074 q2145 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2155 := Oom.fuse_cancel _ _ _ _ _ _ q2154 q2085 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2156 := Oom.fuse_both _ _ _ _ _ _ q2155 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2157 := Oom.fuse_neg _ _ _ _ _ _ q2156 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2153
   let q2158 := Oom.dot (Int.ofNat 1) q2145 Oom.dotZ
   have q2159 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2085 q2158))) _ (Oom.Laws.L_leRow _ _ q2128) q2157
   have q2160 := Oom.fuse_pos _ _ _ _ _ _ q2096 rfl rfl rfl true _ q2126 (Oom.FM.Forward.toHolds _ _ q2159)
   have q2161 := Oom.fuse_neg _ _ _ _ _ _ q2092 rfl rfl rfl false false q2160
   have q2162 := Oom.fuse_left _ _ _ _ _ _ q113 q220 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2163 := Oom.fuse_cancel _ _ _ _ _ _ q2162 q1526 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2164 := Oom.fuse_both _ _ _ _ _ _ q2163 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2165 := Oom.fuse_pos _ _ _ _ _ _ q1845 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1282
   have q2166 := Oom.fuse_pos _ _ _ _ _ _ q2164 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2165 q1874
   have q2167 := Oom.fuse_cancel _ _ _ _ _ _ q2075 q2084 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2168 := Oom.fuse_both _ _ _ _ _ _ q2167 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2169 := Oom.fuse_neg _ _ _ _ _ _ q2168 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2166
   have q2170 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2088 q2161 q2169)
   have q2171 := Oom.fuse_cancel _ _ _ _ _ _ q1194 q1526 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2172 := Oom.fuse_cancel _ _ _ _ _ _ q2171 q2084 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2173 := Oom.fuse_both _ _ _ _ _ _ q2172 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2174 := Oom.fuse_pos _ _ _ _ _ _ q2173 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2170
   let q2175 := @Oom.L (@Finset.sum (Fin (Level.n l)) ℕ _ (@Finset.univ (Fin (Level.n l)) (Fintype.ofFinite (Fin (Level.n l)))) (fun i => q9))
   have q2176 := Oom.fuse_left _ _ _ _ _ _ q2075 q2084 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2177 := Oom.fuse_cancel _ _ _ _ _ _ q2176 q2175 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2178 := Oom.fuse_both _ _ _ _ _ _ q2177 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2179 := Oom.fuse_neg _ _ _ _ _ _ q2178 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2174
   have q2180 := @Oom.sum_bound (Fin (Level.n l)) (Fintype.ofFinite (Fin (Level.n l))) (fun i => q9)
   have q2181 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2175 (Oom.dot (Int.ofNat 1) q2084 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2180) q2179
   have q2182 := Oom.fuse_cancel _ _ _ _ _ _ q2171 q2175 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2183 := Oom.fuse_both _ _ _ _ _ _ q2182 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2184 := Oom.fuse_pos _ _ _ _ _ _ q2183 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2181)
   have q2185 := Oom.fuse_left _ _ _ _ _ _ q2075 q2175 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2186 := Oom.fuse_cancel _ _ _ _ _ _ q2185 q2076 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2187 := Oom.fuse_both _ _ _ _ _ _ q2186 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2188 := Oom.fuse_neg _ _ _ _ _ _ q2187 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2184
   have q2189 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2076 (Oom.dot (Int.ofNat 1) q2175 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2081) q2188
   have q2190 := Oom.fuse_cancel _ _ _ _ _ _ q2171 q2076 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2191 := Oom.fuse_both _ _ _ _ _ _ q2190 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2192 := Oom.fuse_pos _ _ _ _ _ _ q2191 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2189)
   have q2193 := Oom.fuse_neg _ _ _ _ _ _ q2079 rfl rfl rfl false false q2192
   have q2194 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2070 (Oom.dot (Int.ofNat 1) q2076 Oom.dotZ)))) _ q2073 q2193
   have q2195 := Oom.fuse_pos _ _ _ _ _ _ q2072 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ q1852 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1282)
     (Oom.FM.Forward.toHolds _ _ q2194)
   have q2196 := Oom.fuse_left _ _ _ _ _ _ q2038 q2070 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q2197 := Oom.L (q15 + q2066)
   have q2198 := Oom.fuse_cancel _ _ _ _ _ _ q2196 q2197 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2199 := Oom.fuse_both _ _ _ _ _ _ q2198 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2200 := Oom.fuse_neg _ _ _ _ _ _ q2199 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2195
   have q2201 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_pi _ _ _ q2056 q2063))
   let q2203 := Oom.L (q2083 * peak fun (i : Fin (Level.n l)) => q18)
   let q2204 := Oom.L (peak fun (i : Fin (Level.n l)) => q18)
   have q2207 := fun (q2202 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2203 (Oom.dot (Int.ofNat 1) q2204 (Oom.dot (Int.ofNat 1) (Oom.L q2083) Oom.dotZ))))) (q2205 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2203 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q2083 _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2203 _ _ _ (@Oom.Order.step _ _ _ q2204 _ _ rfl) rfl) q2202) q2205
   have q2208 := Oom.fuse_left _ _ _ _ _ _ q2038 (Oom.L q2083) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2209 := Oom.fuse_left _ _ _ _ _ _ q2208 q2204 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2210 := Oom.fuse_cancel _ _ _ _ _ _ q2209 q2203 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2211 := Oom.fuse_both _ _ _ _ _ _ q2210 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2212 := Oom.fuse_left _ _ _ _ _ _ q2043 q1526 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2213 := Oom.fuse_left _ _ _ _ _ _ q2212 (Oom.L q2083) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2214 := Oom.fuse_cancel _ _ _ _ _ _ q2213 q2204 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2215 := Oom.fuse_both _ _ _ _ _ _ q2214 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2217 := peak_le (fun (q2216 : Fin (Level.n l)) => Nat.le_refl q18)
   have q2218 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_pi _ _ _ q2060 q2062))
   have q2219 := @Eq.refl ℕ (@Finset.sum (Fin (Level.w l)) ℕ _ (@Finset.univ (Fin (Level.w l)) (Fintype.ofFinite (Fin (Level.w l)))) (fun i => width Bool))
   have q2220 := Oom.eq_le (tally fun (i : Fin (Level.w l)) => width Bool) _ q2219
   let q2222 := Oom.L (Nat.card (Fin (Level.w l)) * peak fun (i : Fin (Level.w l)) => width Bool)
   have q2225 := fun (q2221 : Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q2222 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (peak fun (i : Fin (Level.w l)) => width Bool)) (Oom.dot (Int.ofNat
     (nat_lit 1)) (Oom.L (Nat.card (Fin (Level.w l)))) Oom.dotZ))))) (q2223 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2222 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2222 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q2221) q2223
   have q2226 := Oom.fuse_left _ _ _ _ _ _ q2037 (Oom.L (Nat.card (Fin (Level.w l)))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2227 := Oom.fuse_left _ _ _ _ _ _ q2226 (Oom.L (peak fun (i : Fin (Level.w l)) => width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2228 := Oom.fuse_cancel _ _ _ _ _ _ q2227 q2222 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2229 := Oom.fuse_both _ _ _ _ _ _ q2228 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2230 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin (Level.w l)))
   have q2234 := fun (q2231 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1814 (Oom.dot (Int.ofNat 1) q1819 q238)))) (q2232 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1815)) => And.left
     (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1814 _ _ _ (@Oom.Order.step _ _ q220 q1819 _ q238 rfl) rfl) q2231) q2232
   have q2235 := Oom.fuse_both _ _ _ _ _ _ q125 q220 (Int.ofNat 1) (Int.ofNat 105) (Int.negSucc 103) rfl
   have q2236 := Oom.fuse_left _ _ _ _ _ _ q2235 q1819 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2237 := Oom.fuse_cancel _ _ _ _ _ _ q2236 q1814 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2238 := Oom.fuse_both _ _ _ _ _ _ q2237 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2239 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ shield 104 :)) _ (shield_eq 104) (@Eq.refl Bool true)
   have q2240 := Oom.fuse_right _ _ _ _ _ _ q1830 q220 (Int.ofNat 104) (Int.negSucc 0) rfl
   have q2241 := Oom.fuse_left _ _ _ _ _ _ q2240 q252 (Int.ofNat 104) (Int.ofNat 1) rfl
   have q2242 := Oom.fuse_cancel _ _ _ _ _ _ q2241 q1819 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2243 := Oom.fuse_both _ _ _ _ _ _ q2242 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2244 := Oom.fuse_neg _ _ _ _ _ _ q2243 rfl rfl rfl false false q1198
   have q2245 := Oom.fuse_right _ _ _ _ _ _ q125 q220 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q2246 := Oom.fuse_cancel _ _ _ _ _ _ q2245 q1819 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2247 := Oom.fuse_both _ _ _ _ _ _ q2246 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2248 := Oom.fuse_pos _ _ _ _ _ _ q1852 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1282
   have q2249 := Oom.fuse_neg _ _ _ _ _ _ q2247 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2248
   have q2250 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1819 (Oom.dot (Int.ofNat 104) q252 Oom.dotZ)))) (Oom.Miss false q1822) _ q2239 q2244 q2249
   have q2251 := Oom.fuse_cancel _ _ _ _ _ _ q113 q220 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q2252 := Oom.fuse_cancel _ _ _ _ _ _ q2251 q1819 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2253 := Oom.fuse_both _ _ _ _ _ _ q2252 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2254 := Oom.fuse_pos _ _ _ _ _ _ q2253 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2250)
   have q2255 := Oom.fuse_neg _ _ _ _ _ _ q2238 rfl rfl rfl false false q2254
   have q2256 := Oom.FM.Forward.lift2 _ _ _ q2234 q2255 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ q1815 _ q1599 (@Oom.fuse_cancel _ _ _ _ q1011 q1599 q2037 q1814 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.fuse_pos _ _ _ _ _ _ q1882 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1282))
   have q2257 := Oom.fuse_cancel _ _ _ _ _ _ q2043 q1814 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2258 := Oom.fuse_both _ _ _ _ _ _ q2257 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2259 := Oom.fuse_pos _ _ _ _ _ _ q2258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2256)
   have q2260 := Oom.fuse_left _ _ _ _ _ _ q2037 q1814 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2261 := Oom.fuse_cancel _ _ _ _ _ _ q2260 q1758 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2262 := Oom.fuse_both _ _ _ _ _ _ q2261 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2263 := Oom.fuse_neg _ _ _ _ _ _ q2262 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2259
   have q2264 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1758 (Oom.dot (Int.ofNat 1) q1814 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q2263
   have q2265 := Oom.fuse_cancel _ _ _ _ _ _ q2043 q1758 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2266 := Oom.fuse_both _ _ _ _ _ _ q2265 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2267 := Oom.fuse_pos _ _ _ _ _ _ q2266 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2264)
   have q2268 := Oom.fuse_left _ _ _ _ _ _ q2037 q1758 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2269 := Oom.fuse_cancel _ _ _ _ _ _ q2268 (Oom.L (Nat.card (Fin (Level.w l)))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2270 := Oom.fuse_both _ _ _ _ _ _ q2269 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2271 := Oom.fuse_neg _ _ _ _ _ _ q2270 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2267
   have q2272 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Fin (Level.w l)))) (Oom.dot (Int.ofNat 1) q1758 Oom.dotZ)))) _ q2230 q2271
   have q2273 := Oom.fuse_cancel _ _ _ _ _ _ q2043 (Oom.L (Nat.card (Fin (Level.w l)))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2274 := Oom.fuse_both _ _ _ _ _ _ q2273 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2275 := Oom.fuse_pos _ _ _ _ _ _ q2274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2272)
   have q2277 := fun (q2276 : Fin (Level.w l)) => Nat.le_refl (width Bool)
   have q2278 := Oom.fuse_cancel _ _ _ _ _ _ q113 (Oom.L (width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2279 := Oom.fuse_both _ _ _ _ _ _ q2278 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2280 := Oom.fuse_left _ _ _ _ _ _ q125 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2281 := Oom.fuse_cancel _ _ _ _ _ _ q2280 (Oom.L (width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2282 := Oom.fuse_both _ _ _ _ _ _ q2281 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2283 := Oom.fuse_cancel _ _ _ _ _ _ q113 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2284 := Oom.fuse_both _ _ _ _ _ _ q2283 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2285 := Oom.fuse_pos _ _ _ _ _ _ q2284 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
   have q2286 := Oom.fuse_neg _ _ _ _ _ _ q2282 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2285
   have q2287 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ width_bool)) q2286
   have q2288 := Oom.fuse_pos _ _ _ _ _ _ q2279 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2287)
   have q2289 := Oom.fuse_left _ _ _ _ _ _ q125 (Oom.L (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2290 := Oom.fuse_cancel _ _ _ _ _ _ q2289 (Oom.L (peak fun (i : Fin (Level.w l)) => width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2291 := Oom.fuse_both _ _ _ _ _ _ q2290 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2292 := Oom.fuse_neg _ _ _ _ _ _ q2291 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2288
   have q2293 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (peak fun (i : Fin (Level.w l)) => width Bool)) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L
     (width Bool)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q2277)) q2292
   have q2294 := Oom.fuse_left _ _ _ _ _ _ q1659 (Oom.L (Nat.card (Fin (Level.w l)))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2295 := Oom.fuse_cancel _ _ _ _ _ _ q2294 (Oom.L (peak fun (i : Fin (Level.w l)) => width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2296 := Oom.fuse_both _ _ _ _ _ _ q2295 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2297 := Oom.fuse_pos _ _ _ _ _ _ q2296 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2275 (Oom.FM.Forward.toHolds _ _ q2293)
   have q2298 := Oom.fuse_neg _ _ _ _ _ _ q2229 rfl rfl rfl false false q2297
   have q2299 := Oom.FM.Forward.lift2 _ _ _ q2225 q2298 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ q1599 (@Oom.fuse_cancel _ _ _ _ q1011 q1599 q2037 q2222 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.fuse_pos _ _ _ _ _ _ q1882 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1282))
   have q2300 := Oom.fuse_cancel _ _ _ _ _ _ q2043 q2222 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2301 := Oom.fuse_both _ _ _ _ _ _ q2300 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2302 := Oom.fuse_pos _ _ _ _ _ _ q2301 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2299)
   have q2303 := Oom.fuse_left _ _ _ _ _ _ q2037 q2222 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2304 := Oom.fuse_cancel _ _ _ _ _ _ q2303 (@Oom.L (@Finset.sum (Fin (Level.w l)) ℕ _ (@Finset.univ (Fin (Level.w l)) (Fintype.ofFinite (Fin (Level.w l)))) (fun i => width Bool))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2305 := Oom.fuse_both _ _ _ _ _ _ q2304 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2306 := Oom.fuse_neg _ _ _ _ _ _ q2305 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2302
   have q2307 := @Oom.sum_bound (Fin (Level.w l)) (Fintype.ofFinite (Fin (Level.w l))) (fun i => width Bool)
   have q2308 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum (Fin (Level.w l)) ℕ _ (@Finset.univ (Fin (Level.w l)) (Fintype.ofFinite (Fin (Level.w l)))) (fun i =>
     width Bool))) (Oom.dot (Int.ofNat 1) q2222 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2307) q2306
   have q2309 := Oom.fuse_cancel _ _ _ _ _ _ q2043 (@Oom.L (@Finset.sum (Fin (Level.w l)) ℕ _ (@Finset.univ (Fin (Level.w l)) (Fintype.ofFinite (Fin (Level.w l)))) (fun i => width Bool))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2310 := Oom.fuse_both _ _ _ _ _ _ q2309 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2311 := Oom.fuse_pos _ _ _ _ _ _ q2310 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2308)
   have q2312 := Oom.fuse_left _ _ _ _ _ _ q2037 (@Oom.L (@Finset.sum (Fin (Level.w l)) ℕ _ (@Finset.univ (Fin (Level.w l)) (Fintype.ofFinite (Fin (Level.w l)))) (fun i => width Bool))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2313 := Oom.fuse_cancel _ _ _ _ _ _ q2312 (Oom.L (tally fun (i : Fin (Level.w l)) => width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2314 := Oom.fuse_both _ _ _ _ _ _ q2313 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2315 := Oom.fuse_neg _ _ _ _ _ _ q2314 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2311
   have q2316 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (Oom.L (tally fun (i : Fin (Level.w l)) => width Bool)) (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum (Fin (Level.w l)) ℕ _
     (@Finset.univ (Fin (Level.w l)) (Fintype.ofFinite (Fin (Level.w l)))) (fun i => width Bool))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2220) q2315
   have q2317 := Oom.fuse_cancel _ _ _ _ _ _ q2043 (Oom.L (tally fun (i : Fin (Level.w l)) => width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2318 := Oom.fuse_both _ _ _ _ _ _ q2317 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2319 := Oom.fuse_pos _ _ _ _ _ _ q2318 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2316)
   have q2320 := Oom.fuse_left _ _ _ _ _ _ q2037 (Oom.L (tally fun (i : Fin (Level.w l)) => width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2321 := Oom.fuse_cancel _ _ _ _ _ _ q2320 (Oom.L q18) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2322 := Oom.fuse_both _ _ _ _ _ _ q2321 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2323 := Oom.fuse_neg _ _ _ _ _ _ q2322 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2319
   have q2324 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L q18) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (tally fun (i : Fin (Level.w l)) =>
     width Bool)) Oom.dotZ)))) _ q2218 q2323
   have q2325 := Oom.fuse_cancel _ _ _ _ _ _ q2043 (Oom.L q18) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2326 := Oom.fuse_both _ _ _ _ _ _ q2325 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2327 := Oom.fuse_pos _ _ _ _ _ _ q2326 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2324)
   have q2328 := Oom.fuse_left _ _ _ _ _ _ q2037 (Oom.L q18) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2329 := Oom.fuse_cancel _ _ _ _ _ _ q2328 q2204 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2330 := Oom.fuse_both _ _ _ _ _ _ q2329 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2331 := Oom.fuse_neg _ _ _ _ _ _ q2330 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2327
   let q2332 := Oom.dot (Int.ofNat 1) (Oom.L q18) Oom.dotZ
   have q2333 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2204 q2332))) _ (Oom.Laws.L_leRow _ _ q2217) q2331
   have q2334 := Oom.fuse_pos _ _ _ _ _ _ q2215 rfl rfl rfl true _ q2126 (Oom.FM.Forward.toHolds _ _ q2333)
   have q2335 := Oom.fuse_neg _ _ _ _ _ _ q2211 rfl rfl rfl false false q2334
   have q2336 := Oom.fuse_cancel _ _ _ _ _ _ q2038 q2203 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2337 := Oom.fuse_both _ _ _ _ _ _ q2336 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2338 := Oom.fuse_cancel _ _ _ _ _ _ q1659 q1526 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2339 := Oom.fuse_both _ _ _ _ _ _ q2338 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2340 := Oom.fuse_pos _ _ _ _ _ _ q1882 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1282
   have q2341 := Oom.fuse_pos _ _ _ _ _ _ q2339 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2340 q1874
   have q2342 := Oom.fuse_neg _ _ _ _ _ _ q2337 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2341
   have q2343 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2207 q2335 q2342)
   have q2344 := Oom.fuse_cancel _ _ _ _ _ _ q2044 q2203 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2345 := Oom.fuse_both _ _ _ _ _ _ q2344 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2346 := Oom.fuse_pos _ _ _ _ _ _ q2345 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2343
   have q2347 := Oom.fuse_left _ _ _ _ _ _ q2038 q2203 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q2348 := @Oom.L (@Finset.sum (Fin (Level.n l)) ℕ _ (@Finset.univ (Fin (Level.n l)) (Fintype.ofFinite (Fin (Level.n l)))) (fun i => q18))
   have q2349 := Oom.fuse_cancel _ _ _ _ _ _ q2347 q2348 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2350 := Oom.fuse_both _ _ _ _ _ _ q2349 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2351 := Oom.fuse_neg _ _ _ _ _ _ q2350 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2346
   have q2352 := @Oom.sum_bound (Fin (Level.n l)) (Fintype.ofFinite (Fin (Level.n l))) (fun i => q18)
   have q2353 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2348 (Oom.dot (Int.ofNat 1) q2203 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2352) q2351
   have q2354 := Oom.fuse_cancel _ _ _ _ _ _ q2044 q2348 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2355 := Oom.fuse_both _ _ _ _ _ _ q2354 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2356 := Oom.fuse_pos _ _ _ _ _ _ q2355 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2353)
   have q2357 := Oom.fuse_left _ _ _ _ _ _ q2038 q2348 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q2358 := Oom.L (tally fun (i : Fin (Level.n l)) => q18)
   have q2359 := Oom.fuse_cancel _ _ _ _ _ _ q2357 q2358 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2360 := Oom.fuse_both _ _ _ _ _ _ q2359 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2361 := Oom.fuse_neg _ _ _ _ _ _ q2360 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2356
   have q2362 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2358 (Oom.dot (Int.ofNat 1) q2348 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q2361
   have q2363 := Oom.fuse_cancel _ _ _ _ _ _ q2044 q2358 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2364 := Oom.fuse_both _ _ _ _ _ _ q2363 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2365 := Oom.fuse_pos _ _ _ _ _ _ q2364 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2362)
   have q2366 := Oom.fuse_left _ _ _ _ _ _ q2038 q2358 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q2367 := Oom.L q23
   have q2368 := Oom.fuse_cancel _ _ _ _ _ _ q2366 q2367 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2369 := Oom.fuse_both _ _ _ _ _ _ q2368 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2370 := Oom.fuse_neg _ _ _ _ _ _ q2369 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2365
   have q2371 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2367 (Oom.dot (Int.ofNat 1) q2358 Oom.dotZ)))) _ q2201 q2370
   have q2372 := Oom.fuse_cancel _ _ _ _ _ _ q2044 q2367 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2373 := Oom.fuse_both _ _ _ _ _ _ q2372 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2374 := Oom.fuse_pos _ _ _ _ _ _ q2373 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2371)
   have q2375 := Oom.fuse_left _ _ _ _ _ _ q2038 q2367 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q2376 := Oom.L (q23 + q23)
   have q2377 := Oom.fuse_cancel _ _ _ _ _ _ q2375 q2376 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2378 := Oom.fuse_both _ _ _ _ _ _ q2377 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2379 := Oom.fuse_neg _ _ _ _ _ _ q2378 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2374
   let q2380 := Oom.dot (Int.ofNat 1) q2367 Oom.dotZ
   let q2381 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2376 q2380)
   have q2382 := Oom.FM.Forward.lift2 (Oom.Miss false q2381) (Oom.Miss false q2381) _ (And.left (@Oom.Laws.L_add_up q23 q23 _ rfl)) q2379 q2379
   have q2383 := Oom.fuse_cancel _ _ _ _ _ _ q2044 q2376 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2384 := Oom.fuse_both _ _ _ _ _ _ q2383 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q2385 := Oom.fuse_pos _ _ _ _ _ _ q2384 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2382)
   have q2386 := Oom.fuse_left _ _ _ _ _ _ q2038 q2376 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q2387 := Oom.L q2066
   have q2388 := Oom.fuse_cancel _ _ _ _ _ _ q2386 q2387 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2389 := Oom.fuse_both _ _ _ _ _ _ q2388 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2390 := Oom.fuse_neg _ _ _ _ _ _ q2389 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2385
   have q2391 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2387 (Oom.dot (Int.ofNat 1) q2376 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q2066 _ (@Oom.eq_le q2066 _ (@width_prod _ _ _ _
     (@instFinitePinForall _ _ _ q2056 q2063) (@instFinitePinForall _ _ _ q2056 q2063)))) q2390
   have q2392 := Oom.fuse_cancel _ _ _ _ _ _ q2044 q2387 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2393 := Oom.fuse_both _ _ _ _ _ _ q2392 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q2394 := Oom.fuse_pos _ _ _ _ _ _ q2393 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2391)
   have q2395 := Oom.fuse_left _ _ _ _ _ _ q2038 q2387 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2396 := Oom.fuse_cancel _ _ _ _ _ _ q2395 q2197 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2397 := Oom.fuse_both _ _ _ _ _ _ q2396 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2398 := Oom.fuse_neg _ _ _ _ _ _ q2397 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2394
   let q2399 := Oom.dot (Int.ofNat 1) q2070 Oom.dotZ
   have q2400 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2197 q2399))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2197 (Oom.dot
     (Int.ofNat 1) q2387 Oom.dotZ)))) _ (And.left q2067) q2200 q2398
   have q2401 := Oom.fuse_cancel _ _ _ _ _ _ q2044 q2197 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2402 := Oom.fuse_both _ _ _ _ _ _ q2401 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q2403 := Oom.fuse_pos _ _ _ _ _ _ q2402 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2400)
   have q2404 := Oom.fuse_left _ _ _ _ _ _ q2038 q2197 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q2405 := Oom.L (width ((Fin (Level.n l) → Fin (Level.n l)) × (Fin (Level.n l) → Fin (Level.w l) → Bool) × (Fin (Level.n l) → Fin (Level.w l) → Bool)))
   have q2406 := Oom.fuse_cancel _ _ _ _ _ _ q2404 q2405 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2407 := Oom.fuse_both _ _ _ _ _ _ q2406 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q2408 := Oom.fuse_neg _ _ _ _ _ _ q2407 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2403
   have q2409 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2405 (Oom.dot (Int.ofNat 1) q2197 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q2065)) q2408
   have q2410 := Oom.fuse_cancel _ _ _ _ _ _ q2044 q2405 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2411 := Oom.fuse_both _ _ _ _ _ _ q2410 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q2412 := Oom.fuse_pos _ _ _ _ _ _ q2411 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2409)
   have q2413 := Oom.fuse_left _ _ _ _ _ _ q2038 q2405 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2414 := Oom.fuse_cancel _ _ _ _ _ _ q2413 q2048 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2415 := Oom.fuse_both _ _ _ _ _ _ q2414 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q2416 := Oom.fuse_neg _ _ _ _ _ _ q2415 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2412
   have q2417 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2048 (Oom.dot (Int.ofNat 1) q2405 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Call.bus_width _ _))) q2416
   have q2418 := Oom.fuse_left _ _ _ _ _ _ q2044 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2419 := Oom.fuse_cancel _ _ _ _ _ _ q2418 q2048 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2420 := Oom.fuse_both _ _ _ _ _ _ q2419 Oom.dotU (Int.negSucc 3) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q2421 := Oom.fuse_cancel _ _ _ _ _ _ q113 (Oom.L 4) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2422 := Oom.fuse_both _ _ _ _ _ _ q2421 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q2423 := Oom.fuse_pos _ _ _ _ _ _ q2422 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 4 (@Eq.refl ℕ 4) 2 (@Eq.refl Bool true)))
   have q2424 := Oom.fuse_pos _ _ _ _ _ _ q2420 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2423 (Oom.FM.Forward.toHolds _ _ q2417)
   have q2425 := Oom.fuse_neg _ _ _ _ _ _ q2055 rfl rfl rfl false false q2424
   have q2426 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 5)
   have q2427 := Oom.fuse_left _ _ _ _ _ _ q2426 q220 (Int.negSucc 104) (Int.negSucc 20) rfl
   have q2428 := Oom.fuse_cancel _ _ _ _ _ _ q2427 q1526 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2429 := Oom.fuse_both _ _ _ _ _ _ q2428 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2430 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 21) (Int.ofNat 84000000000000000000000000000000000000000000000000000000000000000000001240)
   have q2431 := Oom.fuse_cancel _ _ _ _ _ _ q2430 q220 (Int.negSucc 20) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2432 := @Eq.refl ℤ (Int.negSucc 84000000000000000000000000000000000000000000000000000000000000000000001239)
   have q2433 := Oom.fuse_both _ _ _ _ _ _ q2431 Oom.dotU (Int.negSucc 0) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058) (Int.negSucc 0) q2432
   have q2434 := Oom.fuse_pos _ _ _ _ _ _ q2433 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1282
   have q2435 := Oom.fuse_pos _ _ _ _ _ _ q2429 rfl rfl rfl true _ q2434 q1874
   have q2436 := Oom.fuse_cancel _ _ _ _ _ _ q2038 q2039 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2437 := Oom.fuse_both _ _ _ _ _ _ q2436 Oom.dotU (Int.negSucc 0) (Int.ofNat 4) (Int.negSucc 4) rfl
   have q2438 := Oom.fuse_neg _ _ _ _ _ _ q2437 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2435
   have q2439 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2051 q2425 q2438)
   have q2440 := Oom.fuse_pos _ _ _ _ _ _ q2046 rfl rfl rfl true _ Oom.miss_zero q2439
   have q2441 := Oom.fuse_neg _ _ _ _ _ _ q2042 rfl rfl rfl false false q2440
   have q2442 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
   have q2443 := Oom.fuse_left _ _ _ _ _ _ q125 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2444 := Oom.fuse_cancel _ _ _ _ _ _ q2443 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2445 := Oom.fuse_both _ _ _ _ _ _ q2444 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2446 := Oom.fuse_cancel _ _ _ _ _ _ q113 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2447 := Oom.fuse_both _ _ _ _ _ _ q2446 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q2448 := Oom.fuse_pos _ _ _ _ _ _ q2447 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_zeroRow _ rfl))
   have q2449 := Oom.fuse_neg _ _ _ _ _ _ q2445 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2448
   have q2450 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q2442) q2449 (@Oom.FM.Forward.constImp _ _
     (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ q2446 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _
     (Oom.Laws.L_zeroRow _ rfl))))
   have q2451 := Oom.fuse_cancel _ _ _ _ _ _ q113 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2452 := Oom.fuse_both _ _ _ _ _ _ q2451 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2453 := Oom.fuse_pos _ _ _ _ _ _ q2452 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q2450)
   have q2454 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) q2028 q1730))) _ q2453
   have q2455 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2028 (Oom.dot (Int.ofNat 1) q2039 Oom.dotZ)))) _ _ (And.right q2036) q2441 q2454
   have q2456 := Oom.fuse_pos _ _ _ _ _ _ q2030 rfl rfl rfl true _ q2035 (Oom.FM.Forward.toHolds _ _ q2455)
   have q2457 := Oom.fuse_left _ _ _ _ _ _ q2016 q2028 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2458 := Oom.fuse_cancel _ _ _ _ _ _ q2457 q2017 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2459 := Oom.fuse_both _ _ _ _ _ _ q2458 Oom.dotU (Int.ofNat 1) (Int.ofNat 74) (Int.negSucc 72) (@Eq.refl ℤ (Int.negSucc 72))
   have q2460 := Oom.fuse_neg _ _ _ _ _ _ q2459 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2456
   have q2461 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q29))
   have q2462 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q28))
   have q2463 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q27))
   have q2464 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q26))
   have q2465 := Oom.fuse_both _ _ _ _ _ _ q113 q220 (Int.negSucc 106) (Int.ofNat 3) (Int.negSucc 103) rfl
   have q2466 := Oom.fuse_cancel _ _ _ _ _ _ q2465 q1526 (Int.negSucc 0) (Int.ofNat 1) rfl
   let q2467 := Oom.L q17
   have q2468 := Oom.fuse_cancel _ _ _ _ _ _ q2466 q2467 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2469 := Oom.fuse_both _ _ _ _ _ _ q2468 Oom.dotU (Int.negSucc 69) (Int.ofNat 79) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
   have q2470 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104) (Int.ofNat 416000000000000000000000000000000000000000000000000000000000000000000006127)
   have q2471 := Oom.fuse_cancel _ _ _ _ _ _ q2470 q220 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2472 := @Eq.refl ℤ (Int.negSucc 416000000000000000000000000000000000000000000000000000000000000000000006126)
   have q2473 := Oom.fuse_both _ _ _ _ _ _ q2471 Oom.dotU (Int.ofNat 9) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058) (Int.negSucc 0) q2472
   have q2474 := Oom.fuse_pos _ _ _ _ _ _ q2473 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1282
   have q2475 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q17))
   have q2476 := Oom.fuse_right _ _ _ _ _ _ q125 q220 (Int.ofNat 3) (Int.negSucc 2) rfl
   have q2477 := Oom.fuse_right _ _ _ _ _ _ q2476 q1526 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q2478 := Oom.L q14
   have q2479 := Oom.fuse_left _ _ _ _ _ _ q2477 q2478 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2480 := Oom.fuse_cancel _ _ _ _ _ _ q2479 q2467 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2481 := Oom.fuse_both _ _ _ _ _ _ q2480 Oom.dotU (Int.ofNat 1) (Int.ofNat 79) (Int.negSucc 77) rfl
   have q2482 := Oom.fuse_cancel _ _ _ _ _ _ q113 q220 (Int.negSucc 2) (Int.ofNat 3) rfl
   have q2483 := Oom.fuse_cancel _ _ _ _ _ _ q2482 q1526 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2484 := Oom.fuse_cancel _ _ _ _ _ _ q2483 q2478 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2485 := Oom.fuse_both _ _ _ _ _ _ q2484 Oom.dotU (Int.negSucc 77) (Int.ofNat 78) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2486 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q14))
   have q2487 := And.right (And.right (@Oom.Laws.L_add_up _ q12 q13 rfl))
   let q2489 := 2 ^ shield 64 * (1 + Level.n l)
   let q2490 := q6 ^ 2
   let q2491 := q2489 * q2490
   let q2492 := q6 + q11
   let q2493 := Oom.L (q2491 * q2492)
   let q2494 := Oom.L q2492
   let q2495 := Oom.L q2491
   let q2496 := Oom.dot (Int.ofNat 1) q2495 Oom.dotZ
   have q2499 := fun (q2488 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2493 (Oom.dot (Int.ofNat 1) q2494 q2496)))) (q2497 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2493 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q2491 q2492 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2493 _ _ _ (@Oom.Order.step _ _ q2495 q2494 _ q2496 rfl) rfl) q2488) q2497
   have q2500 := Oom.fuse_left _ _ _ _ _ _ q2477 q2495 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2501 := Oom.fuse_left _ _ _ _ _ _ q2500 q2494 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2502 := Oom.fuse_cancel _ _ _ _ _ _ q2501 q2493 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2503 := Oom.fuse_both _ _ _ _ _ _ q2502 Oom.dotU (Int.ofNat 0) (Int.ofNat 78) (Int.negSucc 77) (@Eq.refl ℤ (Int.negSucc 77))
   have q2504 := Oom.fuse_both _ _ _ _ _ _ q113 q220 (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 1) rfl
   have q2505 := Oom.fuse_left _ _ _ _ _ _ q2504 q1526 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2506 := Oom.fuse_left _ _ _ _ _ _ q2505 q2495 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2507 := Oom.fuse_cancel _ _ _ _ _ _ q2506 q2494 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2508 := Oom.fuse_both _ _ _ _ _ _ q2507 Oom.dotU (Int.negSucc 77) (Int.ofNat 11) (Int.negSucc 66) rfl
   have q2509 := Oom.fuse_cancel _ _ _ _ _ _ q113 q220 (Int.negSucc 1) (Int.ofNat 2) rfl
   have q2510 := Oom.fuse_cancel _ _ _ _ _ _ q2509 q1526 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2511 := Oom.fuse_cancel _ _ _ _ _ _ q2510 q2495 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2512 := Oom.fuse_both _ _ _ _ _ _ q2511 Oom.dotU (Int.negSucc 66) (Int.ofNat 67) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q2514 := Oom.L q2490
   let q2515 := Oom.L q2489
   have q2518 := fun (q2513 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2495 (Oom.dot (Int.ofNat 1) q2514 (Oom.dot (Int.ofNat 1) q2515 Oom.dotZ))))) (q2516 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q2495 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q2491)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2495 _ _ _ (@Oom.Order.step _ _ q2515 q2514 _ _ rfl) rfl) q2513) q2516
   have q2519 := Oom.fuse_right _ _ _ _ _ _ q125 q220 (Int.ofNat 2) (Int.negSucc 1) rfl
   have q2520 := Oom.fuse_right _ _ _ _ _ _ q2519 q1526 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2521 := Oom.fuse_left _ _ _ _ _ _ q2520 q2515 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2522 := Oom.fuse_left _ _ _ _ _ _ q2521 q2514 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2523 := Oom.fuse_cancel _ _ _ _ _ _ q2522 q2495 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2524 := Oom.fuse_both _ _ _ _ _ _ q2523 Oom.dotU (Int.ofNat 0) (Int.ofNat 67) (Int.negSucc 66) rfl
   have q2525 := Oom.fuse_left _ _ _ _ _ _ q2509 q1526 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2526 := Oom.fuse_left _ _ _ _ _ _ q2525 q2515 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2527 := Oom.fuse_cancel _ _ _ _ _ _ q2526 q2514 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2528 := Oom.fuse_both _ _ _ _ _ _ q2527 Oom.dotU (Int.negSucc 66) (Int.ofNat 2) (Int.negSucc 64) (@Eq.refl ℤ (Int.negSucc 64))
   let q2530 := Oom.L (1 + Level.n l)
   have q2533 := fun (q2529 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2515 (Oom.dot (Int.ofNat 1) q2530 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 64)) Oom.dotZ)))) :)) (q2531 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2515 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q2489)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2515 _ _ _
     (@Oom.Order.step _ _ _ q2530 _ _ rfl) rfl) q2529) q2531
   have q2534 := Oom.fuse_left _ _ _ _ _ _ q1582 (Oom.L (2 ^ shield 64) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2535 := Oom.fuse_left _ _ _ _ _ _ q2534 q2530 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2536 := Oom.fuse_cancel _ _ _ _ _ _ q2535 q2515 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2537 := Oom.fuse_both _ _ _ _ _ _ q2536 Oom.dotU (Int.ofNat 0) (Int.ofNat 65) (Int.negSucc 64) (@Eq.refl ℤ (Int.negSucc 64))
   have q2538 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ shield 64 :))
   have q2539 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 64) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 64)) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (shield_eq 64)))
   have q2540 := Oom.fuse_cancel _ _ _ _ _ _ q113 (Oom.V (shield 64)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2541 := Oom.fuse_both _ _ _ _ _ _ q2540 Oom.dotU (Int.negSucc 63) (Int.ofNat 64) (Int.ofNat 0) rfl
   have q2542 := Oom.fuse_pos _ _ _ _ _ _ q2541 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2539
   have q2543 := Oom.fuse_left _ _ _ _ _ _ q125 (Oom.V (shield 64)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2544 := Oom.fuse_cancel _ _ _ _ _ _ q2543 (Oom.L (2 ^ shield 64) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2545 := Oom.fuse_both _ _ _ _ _ _ q2544 Oom.dotU (Int.ofNat 0) (Int.ofNat 64) (Int.negSucc 63) (@Eq.refl ℤ (Int.negSucc 63))
   have q2546 := Oom.fuse_neg _ _ _ _ _ _ q2545 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2542
   have q2547 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 64)) (Oom.dot (Int.ofNat 1) (Oom.V (shield 64)) Oom.dotZ))) :) _ q2538 q2546
   have q2548 := Oom.fuse_cancel _ _ _ _ _ _ q113 (Oom.L (2 ^ shield 64) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2549 := Oom.fuse_both _ _ _ _ _ _ q2548 Oom.dotU (Int.negSucc 63) (Int.ofNat 64) (Int.ofNat 0) rfl
   have q2550 := Oom.fuse_pos _ _ _ _ _ _ q2549 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2547)
   have q2551 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (1 + Level.n l))
   have q2552 := Oom.fuse_left _ _ _ _ _ _ q113 q1526 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2553 := Oom.fuse_cancel _ _ _ _ _ _ q2552 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2554 := Oom.fuse_both _ _ _ _ _ _ q2553 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2555 := Oom.fuse_both _ _ _ _ _ _ q1586 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2556 := Oom.fuse_pos _ _ _ _ _ _ q2555 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1874
   have q2557 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
   have q2558 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) q2557
   have q2559 := Oom.fuse_pos _ _ _ _ _ _ q2554 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2556 q2558
   have q2560 := Oom.fuse_left _ _ _ _ _ _ q1582 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2561 := Oom.fuse_cancel _ _ _ _ _ _ q2560 q2530 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2562 := Oom.fuse_both _ _ _ _ _ _ q2561 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2563 := Oom.fuse_neg _ _ _ _ _ _ q2562 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2559
   have q2564 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2530 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2530 (Oom.dot (Int.ofNat 1) q1759 Oom.dotZ)))) _ (And.left q2551) q2563 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q2119 q2530 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
     (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2118)
   have q2565 := Oom.fuse_left _ _ _ _ _ _ q1586 (Oom.L (2 ^ shield 64) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2566 := Oom.fuse_cancel _ _ _ _ _ _ q2565 q2530 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2567 := Oom.fuse_both _ _ _ _ _ _ q2566 Oom.dotU (Int.negSucc 64) (Int.ofNat 1) (Int.negSucc 63) (@Eq.refl ℤ (Int.negSucc 63))
   have q2568 := Oom.fuse_pos _ _ _ _ _ _ q2567 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2550 (Oom.FM.Forward.toHolds _ _ q2564)
   have q2569 := Oom.fuse_neg _ _ _ _ _ _ q2537 rfl rfl rfl false false q2568
   have q2570 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 66)
   have q2571 := Oom.fuse_cancel _ _ _ _ _ _ q2570 q1526 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2572 := Oom.fuse_both _ _ _ _ _ _ q2571 Oom.dotU (Int.negSucc 65) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2573 := Oom.fuse_pos _ _ _ _ _ _ q2572 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1874
   have q2574 := Oom.fuse_cancel _ _ _ _ _ _ q1582 q2515 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2575 := Oom.fuse_both _ _ _ _ _ _ q2574 Oom.dotU (Int.negSucc 0) (Int.ofNat 65) (Int.negSucc 65) (@Eq.refl ℤ (Int.negSucc 65))
   have q2576 := Oom.fuse_neg _ _ _ _ _ _ q2575 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2573
   have q2577 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2533 q2569 q2576)
   have q2578 := Oom.fuse_cancel _ _ _ _ _ _ q1586 q2515 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2579 := Oom.fuse_both _ _ _ _ _ _ q2578 Oom.dotU (Int.negSucc 64) (Int.ofNat 65) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2580 := Oom.fuse_pos _ _ _ _ _ _ q2579 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2577
   have q2581 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q2490) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
   have q2582 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
   have q2583 := Oom.fuse_right _ _ _ _ _ _ q2582 q220 (Int.ofNat 2) (Int.negSucc 0) rfl
   let q2584 := Oom.L q6
   have q2585 := Oom.fuse_left _ _ _ _ _ _ q2583 q2584 (Int.ofNat 2) (Int.ofNat 1) rfl
   have q2586 := Oom.fuse_cancel _ _ _ _ _ _ q2585 q2514 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2587 := Oom.fuse_both _ _ _ _ _ _ q2586 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q2588 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q6))
   have q2589 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000059)
   have q2590 := Oom.fuse_cancel _ _ _ _ _ _ q2589 q220 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2591 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058)
   have q2592 := Oom.fuse_both _ _ _ _ _ _ q2590 Oom.dotU (Int.ofNat 0) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058) (Int.negSucc 0) q2591
   have q2593 := Oom.fuse_pos _ _ _ _ _ _ q2592 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1282
   have q2594 := Oom.fuse_cancel _ _ _ _ _ _ q2162 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2595 := Oom.fuse_both _ _ _ _ _ _ q2594 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2596 := Oom.fuse_pos _ _ _ _ _ _ q2595 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2593 q2558
   have q2597 := Oom.fuse_left _ _ _ _ _ _ q2074 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2598 := Oom.fuse_cancel _ _ _ _ _ _ q2597 q2584 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2599 := Oom.fuse_both _ _ _ _ _ _ q2598 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2600 := Oom.fuse_neg _ _ _ _ _ _ q2599 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2596
   have q2601 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2584 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2584 q2149))) _ q2588 q2600 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ q2149 q238 _ q2144 q2584 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2143)
   have q2602 := Oom.fuse_cancel _ _ _ _ _ _ q1194 q2584 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2603 := Oom.fuse_both _ _ _ _ _ _ q2602 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q2604 := Oom.fuse_pos _ _ _ _ _ _ q2603 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2601)
   have q2605 := Oom.fuse_neg _ _ _ _ _ _ q2587 rfl rfl rfl false false q2604
   have q2606 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 8000000000000000000000000000000000000000000000000000000000000000000000121)
   have q2607 := Oom.fuse_cancel _ _ _ _ _ _ q2606 q220 (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2608 := @Eq.refl ℤ (Int.negSucc 8000000000000000000000000000000000000000000000000000000000000000000000120)
   have q2609 := Oom.fuse_both _ _ _ _ _ _ q2607 Oom.dotU (Int.negSucc 2) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058) (Int.negSucc 0) q2608
   have q2610 := Oom.fuse_pos _ _ _ _ _ _ q2609 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1282
   have q2611 := Oom.fuse_cancel _ _ _ _ _ _ q2519 q2514 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2612 := Oom.fuse_both _ _ _ _ _ _ q2611 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 2) rfl
   have q2613 := Oom.fuse_neg _ _ _ _ _ _ q2612 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2610
   have q2614 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2514 (Oom.dot (Int.ofNat 2) q2584 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2514 Oom.dotZ))) _ q2581 q2605 q2613
   have q2615 := Oom.fuse_pos _ _ _ _ _ _ q2528 rfl rfl rfl true _ q2580 (Oom.FM.Forward.toHolds _ _ q2614)
   have q2616 := Oom.fuse_neg _ _ _ _ _ _ q2524 rfl rfl rfl false false q2615
   have q2617 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000093)
   have q2618 := Oom.fuse_cancel _ _ _ _ _ _ q2617 q220 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2619 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000092)
   have q2620 := Oom.fuse_both _ _ _ _ _ _ q2618 Oom.dotU (Int.negSucc 33) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058) (Int.negSucc 0) q2619
   have q2621 := Oom.fuse_pos _ _ _ _ _ _ q2620 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1282
   have q2622 := Oom.fuse_left _ _ _ _ _ _ q1623 q220 (Int.negSucc 1) (Int.negSucc 0) rfl
   have q2623 := Oom.fuse_cancel _ _ _ _ _ _ q2622 q1526 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2624 := Oom.fuse_both _ _ _ _ _ _ q2623 Oom.dotU (Int.negSucc 67) (Int.ofNat 0) (Int.negSucc 33) rfl
   have q2625 := Oom.fuse_pos _ _ _ _ _ _ q2624 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2621 q1874
   have q2626 := Oom.fuse_cancel _ _ _ _ _ _ q2520 q2495 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2627 := Oom.fuse_both _ _ _ _ _ _ q2626 Oom.dotU (Int.negSucc 0) (Int.ofNat 67) (Int.negSucc 67) (@Eq.refl ℤ (Int.negSucc 67))
   have q2628 := Oom.fuse_neg _ _ _ _ _ _ q2627 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2625
   have q2629 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2518 q2616 q2628)
   have q2630 := Oom.fuse_pos _ _ _ _ _ _ q2512 rfl rfl rfl true _ Oom.miss_zero q2629
   have q2631 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q2492))
   have q2632 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 9)
   have q2633 := Oom.fuse_cancel _ _ _ _ _ _ q2632 q220 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2634 := Oom.fuse_cancel _ _ _ _ _ _ q2633 q2584 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2635 := Oom.fuse_both _ _ _ _ _ _ q2634 Oom.dotU (Int.negSucc 9) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2636 := Oom.fuse_pos _ _ _ _ _ _ q2635 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q2601)
   have q2637 := Oom.fuse_left _ _ _ _ _ _ q2074 q2584 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2638 := Oom.fuse_cancel _ _ _ _ _ _ q2637 q2494 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2639 := Oom.fuse_both _ _ _ _ _ _ q2638 Oom.dotU (Int.ofNat 1) (Int.ofNat 11) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
   have q2640 := Oom.fuse_neg _ _ _ _ _ _ q2639 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2636
   have q2641 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q11))
   have q2642 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q10))
   have q2643 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q8))
   have q2644 := And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q7))
   have q2645 := Oom.fuse_left _ _ _ _ _ _ q2162 q2584 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2646 := Oom.fuse_cancel _ _ _ _ _ _ q2645 (Oom.L 128) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2647 := Oom.fuse_both _ _ _ _ _ _ q2646 Oom.dotU (Int.negSucc 7) (Int.ofNat 7) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2648 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 128) 7 (@Eq.refl Bool true)
   have q2649 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 128) Oom.dotZ)) q2648
   have q2650 := Oom.fuse_pos _ _ _ _ _ _ q2647 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2604 q2649
   let q2651 := Oom.L q7
   have q2652 := Oom.fuse_left _ _ _ _ _ _ q2637 (Oom.L 128) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2653 := Oom.fuse_cancel _ _ _ _ _ _ q2652 q2651 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2654 := Oom.fuse_both _ _ _ _ _ _ q2653 Oom.dotU (Int.ofNat 0) (Int.ofNat 8) (Int.negSucc 7) (@Eq.refl ℤ (Int.negSucc 7))
   have q2655 := Oom.fuse_neg _ _ _ _ _ _ q2654 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2650
   have q2656 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000068)
   have q2657 := Oom.fuse_cancel _ _ _ _ _ _ q2656 q220 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2658 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000067)
   have q2659 := Oom.fuse_both _ _ _ _ _ _ q2657 Oom.dotU (Int.negSucc 8) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058) (Int.negSucc 0) q2658
   have q2660 := Oom.fuse_pos _ _ _ _ _ _ q2659 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1282
   have q2661 := Oom.fuse_cancel _ _ _ _ _ _ q2074 q2651 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2662 := Oom.fuse_both _ _ _ _ _ _ q2661 Oom.dotU (Int.negSucc 0) (Int.ofNat 8) (Int.negSucc 8) rfl
   have q2663 := Oom.fuse_neg _ _ _ _ _ _ q2662 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2660
   let q2664 := Oom.dot (Int.ofNat 1) q2584 Oom.dotZ
   have q2665 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2651 (Oom.dot (Int.ofNat 1) (Oom.L 128) q2664)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2651 Oom.dotZ))) _ q2644 q2655 q2663
   have q2666 := Oom.fuse_cancel _ _ _ _ _ _ q1194 q2651 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2667 := Oom.fuse_both _ _ _ _ _ _ q2666 Oom.dotU (Int.negSucc 7) (Int.ofNat 8) (Int.ofNat 0) rfl
   have q2668 := Oom.fuse_pos _ _ _ _ _ _ q2667 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2665)
   have q2669 := Oom.fuse_left _ _ _ _ _ _ q2074 q2651 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q2670 := Oom.L q8
   have q2671 := Oom.fuse_cancel _ _ _ _ _ _ q2669 q2670 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2672 := Oom.fuse_both _ _ _ _ _ _ q2671 Oom.dotU (Int.ofNat 0) (Int.ofNat 8) (Int.negSucc 7) (@Eq.refl ℤ (Int.negSucc 7))
   have q2673 := Oom.fuse_neg _ _ _ _ _ _ q2672 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2668
   have q2674 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2670 (Oom.dot (Int.ofNat 1) q2651 Oom.dotZ)))) _ _ (And.right q2643) q2673 (@Oom.FM.Forward.constImp _ _ q2453)
   have q2675 := Oom.fuse_cancel _ _ _ _ _ _ q1194 q2670 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2676 := Oom.fuse_both _ _ _ _ _ _ q2675 Oom.dotU (Int.negSucc 7) (Int.ofNat 8) (Int.ofNat 0) rfl
   have q2677 := Oom.fuse_pos _ _ _ _ _ _ q2676 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2674)
   have q2678 := Oom.fuse_left _ _ _ _ _ _ q2074 q2670 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q2679 := Oom.L q10
   have q2680 := Oom.fuse_cancel _ _ _ _ _ _ q2678 q2679 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2681 := Oom.fuse_both _ _ _ _ _ _ q2680 Oom.dotU (Int.ofNat 1) (Int.ofNat 9) (Int.negSucc 7) (@Eq.refl ℤ (Int.negSucc 7))
   have q2682 := Oom.fuse_neg _ _ _ _ _ _ q2681 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2677
   have q2683 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 8)
   have q2684 := Oom.fuse_cancel _ _ _ _ _ _ q2683 q220 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2685 := Oom.fuse_cancel _ _ _ _ _ _ q2684 q2145 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2686 := Oom.fuse_both _ _ _ _ _ _ q2685 Oom.dotU (Int.negSucc 7) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2687 := Oom.fuse_pos _ _ _ _ _ _ q2686 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q2150)
   have q2688 := Oom.fuse_cancel _ _ _ _ _ _ q2154 q2679 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2689 := Oom.fuse_both _ _ _ _ _ _ q2688 Oom.dotU (Int.ofNat 1) (Int.ofNat 9) (Int.negSucc 7) (@Eq.refl ℤ (Int.negSucc 7))
   have q2690 := Oom.fuse_neg _ _ _ _ _ _ q2689 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2687
   have q2691 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2679 (Oom.dot (Int.ofNat 1) q2670 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2679 q2158))) _ q2642 q2682 q2690
   have q2692 := Oom.fuse_cancel _ _ _ _ _ _ q1194 q2679 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2693 := Oom.fuse_both _ _ _ _ _ _ q2692 Oom.dotU (Int.negSucc 8) (Int.ofNat 9) (Int.ofNat 0) rfl
   have q2694 := Oom.fuse_pos _ _ _ _ _ _ q2693 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2691)
   have q2695 := Oom.fuse_left _ _ _ _ _ _ q2074 q2679 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q2696 := Oom.L q11
   have q2697 := Oom.fuse_cancel _ _ _ _ _ _ q2695 q2696 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2698 := Oom.fuse_both _ _ _ _ _ _ q2697 Oom.dotU (Int.ofNat 1) (Int.ofNat 10) (Int.negSucc 8) (@Eq.refl ℤ (Int.negSucc 8))
   have q2699 := Oom.fuse_neg _ _ _ _ _ _ q2698 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2694
   have q2700 := Oom.fuse_cancel _ _ _ _ _ _ q2154 q2696 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2701 := Oom.fuse_both _ _ _ _ _ _ q2700 Oom.dotU (Int.ofNat 1) (Int.ofNat 10) (Int.negSucc 8) (@Eq.refl ℤ (Int.negSucc 8))
   have q2702 := Oom.fuse_cancel _ _ _ _ _ _ q2633 q2145 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2703 := Oom.fuse_both _ _ _ _ _ _ q2702 Oom.dotU (Int.negSucc 8) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2704 := Oom.fuse_pos _ _ _ _ _ _ q2703 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q2150)
   have q2705 := Oom.fuse_neg _ _ _ _ _ _ q2701 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2704
   let q2706 := Oom.dot (Int.ofNat 1) q2679 Oom.dotZ
   have q2707 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2696 q2706))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2696 q2158))) _ q2641 q2699 q2705
   have q2708 := Oom.fuse_cancel _ _ _ _ _ _ q1194 q2696 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2709 := Oom.fuse_both _ _ _ _ _ _ q2708 Oom.dotU (Int.negSucc 9) (Int.ofNat 10) (Int.ofNat 0) rfl
   have q2710 := Oom.fuse_pos _ _ _ _ _ _ q2709 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2707)
   have q2711 := Oom.fuse_left _ _ _ _ _ _ q2074 q2696 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2712 := Oom.fuse_cancel _ _ _ _ _ _ q2711 q2494 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2713 := Oom.fuse_both _ _ _ _ _ _ q2712 Oom.dotU (Int.ofNat 1) (Int.ofNat 11) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
   have q2714 := Oom.fuse_neg _ _ _ _ _ _ q2713 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2710
   have q2715 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2494 q2664))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2494 (Oom.dot
     (Int.ofNat 1) q2696 Oom.dotZ)))) _ q2631 q2640 q2714
   have q2716 := Oom.fuse_pos _ _ _ _ _ _ q2508 rfl rfl rfl true _ q2630 (Oom.FM.Forward.toHolds _ _ q2715)
   have q2717 := Oom.fuse_neg _ _ _ _ _ _ q2503 rfl rfl rfl false false q2716
   have q2718 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 12000000000000000000000000000000000000000000000000000000000000000000000256)
   have q2719 := Oom.fuse_cancel _ _ _ _ _ _ q2718 q220 (Int.negSucc 2) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2720 := @Eq.refl ℤ (Int.negSucc 12000000000000000000000000000000000000000000000000000000000000000000000255)
   have q2721 := Oom.fuse_both _ _ _ _ _ _ q2719 Oom.dotU (Int.negSucc 78) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058) (Int.negSucc 0) q2720
   have q2722 := Oom.fuse_pos _ _ _ _ _ _ q2721 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1282
   have q2723 := Oom.fuse_left _ _ _ _ _ _ q113 q220 (Int.negSucc 2) (Int.negSucc 2) rfl
   have q2724 := Oom.fuse_cancel _ _ _ _ _ _ q2723 q1526 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2725 := Oom.fuse_both _ _ _ _ _ _ q2724 Oom.dotU (Int.negSucc 78) (Int.ofNat 0) (Int.negSucc 78) rfl
   have q2726 := Oom.fuse_pos _ _ _ _ _ _ q2725 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2722 q1874
   have q2727 := Oom.fuse_cancel _ _ _ _ _ _ q2477 q2493 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2728 := Oom.fuse_both _ _ _ _ _ _ q2727 Oom.dotU (Int.negSucc 0) (Int.ofNat 78) (Int.negSucc 78) (@Eq.refl ℤ (Int.negSucc 78))
   have q2729 := Oom.fuse_neg _ _ _ _ _ _ q2728 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2726
   have q2730 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2499 q2717 q2729)
   have q2731 := Oom.fuse_cancel _ _ _ _ _ _ q2483 q2493 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2732 := Oom.fuse_both _ _ _ _ _ _ q2731 Oom.dotU (Int.negSucc 77) (Int.ofNat 78) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2733 := Oom.fuse_pos _ _ _ _ _ _ q2732 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2730
   let q2734 := Oom.L q12
   have q2735 := Oom.fuse_left _ _ _ _ _ _ q2477 q2493 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2736 := Oom.fuse_cancel _ _ _ _ _ _ q2735 q2734 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2737 := Oom.fuse_both _ _ _ _ _ _ q2736 Oom.dotU (Int.ofNat 0) (Int.ofNat 78) (Int.negSucc 77) (@Eq.refl ℤ (Int.negSucc 77))
   have q2738 := Oom.fuse_neg _ _ _ _ _ _ q2737 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2733
   have q2739 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2734 (Oom.dot (Int.ofNat 1) q2493 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q12 _ (@Oom.eq_le q12 _ rfl)) q2738
   have q2740 := Oom.fuse_cancel _ _ _ _ _ _ q2483 q2734 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2741 := Oom.fuse_both _ _ _ _ _ _ q2740 Oom.dotU (Int.negSucc 77) (Int.ofNat 78) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2742 := Oom.fuse_pos _ _ _ _ _ _ q2741 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2739)
   let q2743 := Oom.L q13
   have q2744 := Oom.fuse_left _ _ _ _ _ _ q2477 q2734 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2745 := Oom.fuse_cancel _ _ _ _ _ _ q2744 q2743 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2746 := Oom.fuse_both _ _ _ _ _ _ q2745 Oom.dotU (Int.ofNat 0) (Int.ofNat 78) (Int.negSucc 77) (@Eq.refl ℤ (Int.negSucc 77))
   have q2747 := Oom.fuse_neg _ _ _ _ _ _ q2746 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2742
   have q2748 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + (0 + 0)))
   have q2749 := Oom.fuse_left _ _ _ _ _ _ q125 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2750 := Oom.fuse_cancel _ _ _ _ _ _ q2749 (Oom.L (0 + 0 + (0 + 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2751 := Oom.fuse_both _ _ _ _ _ _ q2750 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2752 := Oom.fuse_both _ _ _ _ _ _ q2451 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q2753 := Oom.fuse_pos _ _ _ _ _ _ q2752 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2450)
   have q2754 := Oom.fuse_neg _ _ _ _ _ _ q2751 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2753
   have q2755 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + (0 + 0))) (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ)))) _ _ (And.right (And.right q2748)) q2754
     (@Oom.FM.Forward.constImp _ _ q2453)
   have q2756 := Oom.fuse_cancel _ _ _ _ _ _ q113 (Oom.L (0 + 0 + (0 + 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2757 := Oom.fuse_both _ _ _ _ _ _ q2756 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2758 := Oom.fuse_pos _ _ _ _ _ _ q2757 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q2755)
   let q2759 := Oom.dot (Int.ofNat 1) q1526 (Oom.dot (Int.ofNat 3) q220 Oom.dotZ)
   have q2760 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 78) Oom.dotU (Oom.dot (Int.negSucc 0) q2743 q2759))) _ q2758
   have q2761 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2743 (Oom.dot (Int.ofNat 1) q2734 Oom.dotZ)))) _ _ q2487 q2747 q2760
   have q2762 := Oom.fuse_cancel _ _ _ _ _ _ q2483 q2743 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2763 := Oom.fuse_both _ _ _ _ _ _ q2762 Oom.dotU (Int.negSucc 77) (Int.ofNat 78) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2764 := Oom.fuse_pos _ _ _ _ _ _ q2763 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2761)
   have q2765 := Oom.fuse_left _ _ _ _ _ _ q2477 q2743 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2766 := Oom.fuse_cancel _ _ _ _ _ _ q2765 q2478 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2767 := Oom.fuse_both _ _ _ _ _ _ q2766 Oom.dotU (Int.ofNat 0) (Int.ofNat 78) (Int.negSucc 77) (@Eq.refl ℤ (Int.negSucc 77))
   have q2768 := Oom.fuse_neg _ _ _ _ _ _ q2767 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2764
   have q2769 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2478 (Oom.dot (Int.ofNat 1) q2743 Oom.dotZ)))) _ _ (And.left q2486) q2768 (@Oom.FM.Forward.constImp _ _
     (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ q2446 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _
     (Oom.Laws.L_zeroRow _ rfl))))
   have q2770 := Oom.fuse_pos _ _ _ _ _ _ q2485 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2769)
   have q2771 := Oom.fuse_neg _ _ _ _ _ _ q2481 rfl rfl rfl false false q2770
   have q2772 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 8000000000000000000000000000000000000000000000000000000000000000000000195)
   have q2773 := Oom.fuse_cancel _ _ _ _ _ _ q2772 q220 (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2774 := @Eq.refl ℤ (Int.negSucc 8000000000000000000000000000000000000000000000000000000000000000000000194)
   have q2775 := Oom.fuse_both _ _ _ _ _ _ q2773 Oom.dotU (Int.negSucc 76) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058) (Int.negSucc 0) q2774
   have q2776 := Oom.fuse_pos _ _ _ _ _ _ q2775 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1282
   have q2777 := And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q16))
   let q2778 := Oom.L q16
   have q2779 := Oom.fuse_left _ _ _ _ _ _ q2075 q2070 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2780 := Oom.fuse_left _ _ _ _ _ _ q2779 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2781 := Oom.fuse_cancel _ _ _ _ _ _ q2780 q2778 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2782 := Oom.fuse_both _ _ _ _ _ _ q2781 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2783 := Oom.fuse_left _ _ _ _ _ _ q2162 q1526 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2784 := Oom.fuse_left _ _ _ _ _ _ q2783 q2070 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2785 := Oom.fuse_cancel _ _ _ _ _ _ q2784 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2786 := Oom.fuse_both _ _ _ _ _ _ q2785 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2787 := Oom.fuse_pos _ _ _ _ _ _ q2786 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q2171 q2070 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2194)) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)))
   have q2788 := Oom.fuse_neg _ _ _ _ _ _ q2782 rfl rfl rfl false false q2787
   have q2789 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000061)
   have q2790 := Oom.fuse_cancel _ _ _ _ _ _ q2789 q220 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2791 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000060)
   have q2792 := Oom.fuse_both _ _ _ _ _ _ q2790 Oom.dotU (Int.negSucc 1) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058) (Int.negSucc 0) q2791
   have q2793 := Oom.fuse_pos _ _ _ _ _ _ q2792 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1282
   have q2794 := Oom.fuse_both _ _ _ _ _ _ q2163 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
   have q2795 := Oom.fuse_pos _ _ _ _ _ _ q2794 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2793 q1874
   have q2796 := Oom.fuse_cancel _ _ _ _ _ _ q2075 q2778 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2797 := Oom.fuse_both _ _ _ _ _ _ q2796 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q2798 := Oom.fuse_neg _ _ _ _ _ _ q2797 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2795
   have q2799 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2778 (Oom.dot (Int.ofNat 1) (Oom.L 2) q2399)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2778 Oom.dotZ))) _ q2777 q2788 q2798
   have q2800 := Oom.fuse_cancel _ _ _ _ _ _ q2504 q1526 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2801 := Oom.fuse_cancel _ _ _ _ _ _ q2800 q2778 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2802 := Oom.fuse_both _ _ _ _ _ _ q2801 Oom.dotU (Int.negSucc 77) (Int.ofNat 1) (Int.negSucc 76) (@Eq.refl ℤ (Int.negSucc 76))
   have q2803 := Oom.fuse_pos _ _ _ _ _ _ q2802 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2776 (Oom.FM.Forward.toHolds _ _ q2799)
   have q2804 := Oom.fuse_left _ _ _ _ _ _ q2477 q2778 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2805 := Oom.fuse_cancel _ _ _ _ _ _ q2804 q2467 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2806 := Oom.fuse_both _ _ _ _ _ _ q2805 Oom.dotU (Int.ofNat 1) (Int.ofNat 79) (Int.negSucc 77) (@Eq.refl ℤ (Int.negSucc 77))
   have q2807 := Oom.fuse_neg _ _ _ _ _ _ q2806 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2803
   have q2808 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2467 (Oom.dot (Int.ofNat 1) q2478 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2467
     (Oom.dot (Int.ofNat 1) q2778 Oom.dotZ)))) _ q2475 q2771 q2807
   have q2809 := Oom.fuse_pos _ _ _ _ _ _ q2469 rfl rfl rfl true _ q2474 (Oom.FM.Forward.toHolds _ _ q2808)
   let q2810 := Oom.L q26
   have q2811 := Oom.fuse_left _ _ _ _ _ _ q2016 q2467 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2812 := Oom.fuse_cancel _ _ _ _ _ _ q2811 q2810 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2813 := Oom.fuse_both _ _ _ _ _ _ q2812 Oom.dotU (Int.ofNat 1) (Int.ofNat 71) (Int.negSucc 69) (@Eq.refl ℤ (Int.negSucc 69))
   have q2814 := Oom.fuse_neg _ _ _ _ _ _ q2813 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2809
   have q2815 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q25))
   have q2816 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q22))
   have q2817 := And.right (And.right (@Oom.Laws.L_add_up _ q20 q21 rfl))
   let q2819 := q6 + q19
   let q2820 := Oom.L (q2491 * q2819)
   let q2821 := Oom.L q2819
   have q2824 := fun (q2818 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2820 (Oom.dot (Int.ofNat 1) q2821 q2496)))) (q2822 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2820 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q2491 q2819 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2820 _ _ _ (@Oom.Order.step _ _ q2495 q2821 _ q2496 rfl) rfl) q2818) q2822
   have q2825 := Oom.fuse_left _ _ _ _ _ _ q2016 q2495 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2826 := Oom.fuse_left _ _ _ _ _ _ q2825 q2821 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2827 := Oom.fuse_cancel _ _ _ _ _ _ q2826 q2820 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2828 := Oom.fuse_both _ _ _ _ _ _ q2827 Oom.dotU (Int.ofNat 0) (Int.ofNat 69) (Int.negSucc 68) (@Eq.refl ℤ (Int.negSucc 68))
   have q2829 := Oom.fuse_left _ _ _ _ _ _ q2026 q1526 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2830 := Oom.fuse_left _ _ _ _ _ _ q2829 q2495 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2831 := Oom.fuse_cancel _ _ _ _ _ _ q2830 q2821 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2832 := Oom.fuse_both _ _ _ _ _ _ q2831 Oom.dotU (Int.negSucc 68) (Int.ofNat 2) (Int.negSucc 66) (@Eq.refl ℤ (Int.negSucc 66))
   have q2833 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q2819))
   have q2834 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104)
   have q2835 := Oom.fuse_both _ _ _ _ _ _ q2834 q220 (Int.negSucc 104) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2836 := Oom.fuse_cancel _ _ _ _ _ _ q2835 q2584 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2837 := Oom.fuse_both _ _ _ _ _ _ q2836 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q2838 := Oom.fuse_pos _ _ _ _ _ _ q2837 rfl rfl rfl true _ q2593 (Oom.FM.Forward.toHolds _ _ q2601)
   have q2839 := Oom.fuse_left _ _ _ _ _ _ q2037 q2584 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2840 := Oom.fuse_cancel _ _ _ _ _ _ q2839 q2821 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2841 := Oom.fuse_both _ _ _ _ _ _ q2840 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2842 := Oom.fuse_neg _ _ _ _ _ _ q2841 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2838
   have q2843 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q19))
   have q2844 := Oom.fuse_left _ _ _ _ _ _ q2037 q2679 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q2845 := Oom.L q19
   have q2846 := Oom.fuse_cancel _ _ _ _ _ _ q2844 q2845 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2847 := Oom.fuse_both _ _ _ _ _ _ q2846 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2848 := Oom.fuse_cancel _ _ _ _ _ _ q2068 q2679 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2849 := Oom.fuse_both _ _ _ _ _ _ q2848 Oom.dotU (Int.ofNat 0) (Int.ofNat 9) (Int.ofNat 9) rfl
   have q2850 := Oom.fuse_pos _ _ _ _ _ _ q2849 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2474 (Oom.FM.Forward.toHolds _ _ q2691)
   have q2851 := Oom.fuse_neg _ _ _ _ _ _ q2847 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2850
   have q2852 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2845 q2706))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2845 q2332))) _ q2843 q2851
     (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ q2332 q1011 _ q2328 q2845 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q2327)
   have q2853 := Oom.fuse_cancel _ _ _ _ _ _ q2043 q2845 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2854 := Oom.fuse_both _ _ _ _ _ _ q2853 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q2855 := Oom.fuse_pos _ _ _ _ _ _ q2854 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2852)
   have q2856 := Oom.fuse_left _ _ _ _ _ _ q2037 q2845 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2857 := Oom.fuse_cancel _ _ _ _ _ _ q2856 q2821 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2858 := Oom.fuse_both _ _ _ _ _ _ q2857 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2859 := Oom.fuse_neg _ _ _ _ _ _ q2858 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2855
   have q2860 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2821 q2664))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2821 (Oom.dot
     (Int.ofNat 1) q2845 Oom.dotZ)))) _ q2833 q2842 q2859
   have q2861 := Oom.fuse_pos _ _ _ _ _ _ q2832 rfl rfl rfl true _ q2630 (Oom.FM.Forward.toHolds _ _ q2860)
   have q2862 := Oom.fuse_neg _ _ _ _ _ _ q2828 rfl rfl rfl false false q2861
   have q2863 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 107) (Int.ofNat 428000000000000000000000000000000000000000000000000000000000000000000006383)
   have q2864 := Oom.fuse_cancel _ _ _ _ _ _ q2863 q220 (Int.negSucc 106) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2865 := @Eq.refl ℤ (Int.negSucc 428000000000000000000000000000000000000000000000000000000000000000000006382)
   have q2866 := Oom.fuse_both _ _ _ _ _ _ q2864 Oom.dotU (Int.negSucc 69) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058) (Int.negSucc 0) q2865
   have q2867 := Oom.fuse_pos _ _ _ _ _ _ q2866 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1282
   have q2868 := Oom.fuse_left _ _ _ _ _ _ q113 q220 (Int.negSucc 106) (Int.negSucc 106) rfl
   have q2869 := Oom.fuse_cancel _ _ _ _ _ _ q2868 q1526 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2870 := Oom.fuse_both _ _ _ _ _ _ q2869 Oom.dotU (Int.negSucc 69) (Int.ofNat 0) (Int.negSucc 69) rfl
   have q2871 := Oom.fuse_pos _ _ _ _ _ _ q2870 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2867 q1874
   have q2872 := Oom.fuse_cancel _ _ _ _ _ _ q2016 q2820 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2873 := Oom.fuse_both _ _ _ _ _ _ q2872 Oom.dotU (Int.negSucc 0) (Int.ofNat 69) (Int.negSucc 69) (@Eq.refl ℤ (Int.negSucc 69))
   have q2874 := Oom.fuse_neg _ _ _ _ _ _ q2873 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2871
   have q2875 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2824 q2862 q2874)
   have q2876 := Oom.fuse_cancel _ _ _ _ _ _ q2022 q2820 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2877 := Oom.fuse_both _ _ _ _ _ _ q2876 Oom.dotU (Int.negSucc 68) (Int.ofNat 69) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2878 := Oom.fuse_pos _ _ _ _ _ _ q2877 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2875
   let q2879 := Oom.L q20
   have q2880 := Oom.fuse_left _ _ _ _ _ _ q2016 q2820 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2881 := Oom.fuse_cancel _ _ _ _ _ _ q2880 q2879 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2882 := Oom.fuse_both _ _ _ _ _ _ q2881 Oom.dotU (Int.ofNat 0) (Int.ofNat 69) (Int.negSucc 68) (@Eq.refl ℤ (Int.negSucc 68))
   have q2883 := Oom.fuse_neg _ _ _ _ _ _ q2882 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2878
   have q2884 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2879 (Oom.dot (Int.ofNat 1) q2820 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q20 _ (@Oom.eq_le q20 _ rfl)) q2883
   have q2885 := Oom.fuse_cancel _ _ _ _ _ _ q2022 q2879 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2886 := Oom.fuse_both _ _ _ _ _ _ q2885 Oom.dotU (Int.negSucc 68) (Int.ofNat 69) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2887 := Oom.fuse_pos _ _ _ _ _ _ q2886 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2884)
   let q2888 := Oom.L q21
   have q2889 := Oom.fuse_left _ _ _ _ _ _ q2016 q2879 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2890 := Oom.fuse_cancel _ _ _ _ _ _ q2889 q2888 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2891 := Oom.fuse_both _ _ _ _ _ _ q2890 Oom.dotU (Int.ofNat 0) (Int.ofNat 69) (Int.negSucc 68) (@Eq.refl ℤ (Int.negSucc 68))
   have q2892 := Oom.fuse_neg _ _ _ _ _ _ q2891 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2887
   have q2893 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2888 (Oom.dot (Int.ofNat 1) q2879 Oom.dotZ)))) _ _ q2817 q2892 (@Oom.FM.Forward.constImp _ _ q2758)
   have q2894 := Oom.fuse_cancel _ _ _ _ _ _ q2022 q2888 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2895 := Oom.fuse_both _ _ _ _ _ _ q2894 Oom.dotU (Int.negSucc 68) (Int.ofNat 69) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2896 := Oom.fuse_pos _ _ _ _ _ _ q2895 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2893)
   let q2897 := Oom.L q22
   have q2898 := Oom.fuse_left _ _ _ _ _ _ q2016 q2888 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2899 := Oom.fuse_cancel _ _ _ _ _ _ q2898 q2897 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2900 := Oom.fuse_both _ _ _ _ _ _ q2899 Oom.dotU (Int.ofNat 0) (Int.ofNat 69) (Int.negSucc 68) (@Eq.refl ℤ (Int.negSucc 68))
   have q2901 := Oom.fuse_neg _ _ _ _ _ _ q2900 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2896
   have q2902 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2897 (Oom.dot (Int.ofNat 1) q2888 Oom.dotZ)))) _ _ (And.left q2816) q2901 (@Oom.FM.Forward.constImp _ _ q2453)
   have q2903 := Oom.fuse_cancel _ _ _ _ _ _ q2022 q2897 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2904 := Oom.fuse_both _ _ _ _ _ _ q2903 Oom.dotU (Int.negSucc 68) (Int.ofNat 69) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2905 := Oom.fuse_pos _ _ _ _ _ _ q2904 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2902)
   let q2906 := Oom.L q25
   have q2907 := Oom.fuse_left _ _ _ _ _ _ q2016 q2897 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2908 := Oom.fuse_cancel _ _ _ _ _ _ q2907 q2906 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2909 := Oom.fuse_both _ _ _ _ _ _ q2908 Oom.dotU (Int.ofNat 1) (Int.ofNat 70) (Int.negSucc 68) (@Eq.refl ℤ (Int.negSucc 68))
   have q2910 := Oom.fuse_neg _ _ _ _ _ _ q2909 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2905
   have q2911 := Oom.fuse_both _ _ _ _ _ _ q1623 q220 (Int.negSucc 106) (Int.ofNat 105) (Int.negSucc 0) rfl
   have q2912 := Oom.fuse_cancel _ _ _ _ _ _ q2911 q1526 (Int.negSucc 0) (Int.ofNat 1) rfl
   let q2913 := Oom.L q24
   have q2914 := Oom.fuse_cancel _ _ _ _ _ _ q2912 q2913 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2915 := Oom.fuse_both _ _ _ _ _ _ q2914 Oom.dotU (Int.negSucc 68) (Int.ofNat 1) (Int.negSucc 33) (@Eq.refl ℤ (Int.negSucc 67))
   have q2916 := And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q24))
   have q2917 := Oom.fuse_left _ _ _ _ _ _ q1659 q1526 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2918 := Oom.fuse_left _ _ _ _ _ _ q2917 q2367 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2919 := Oom.fuse_cancel _ _ _ _ _ _ q2918 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2920 := Oom.fuse_both _ _ _ _ _ _ q2919 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2921 := Oom.fuse_pos _ _ _ _ _ _ q2920 rfl rfl rfl true _ q2374 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)))
   have q2922 := Oom.fuse_left _ _ _ _ _ _ q2375 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2923 := Oom.fuse_cancel _ _ _ _ _ _ q2922 q2913 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2924 := Oom.fuse_both _ _ _ _ _ _ q2923 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2925 := Oom.fuse_neg _ _ _ _ _ _ q2924 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2921
   have q2926 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105) (Int.ofNat 420000000000000000000000000000000000000000000000000000000000000000000006197)
   have q2927 := Oom.fuse_cancel _ _ _ _ _ _ q2926 q220 (Int.negSucc 104) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2928 := @Eq.refl ℤ (Int.negSucc 420000000000000000000000000000000000000000000000000000000000000000000006196)
   have q2929 := Oom.fuse_both _ _ _ _ _ _ q2927 Oom.dotU (Int.negSucc 1) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058) (Int.negSucc 0) q2928
   have q2930 := Oom.fuse_pos _ _ _ _ _ _ q2929 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1282
   have q2931 := Oom.fuse_both _ _ _ _ _ _ q2338 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
   have q2932 := Oom.fuse_pos _ _ _ _ _ _ q2931 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2930 q1874
   have q2933 := Oom.fuse_cancel _ _ _ _ _ _ q2038 q2913 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2934 := Oom.fuse_both _ _ _ _ _ _ q2933 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) rfl
   have q2935 := Oom.fuse_neg _ _ _ _ _ _ q2934 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2932
   have q2936 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2913 (Oom.dot (Int.ofNat 1) (Oom.L 2) q2380)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2913 Oom.dotZ))) _ q2916 q2925 q2935
   have q2937 := Oom.fuse_pos _ _ _ _ _ _ q2915 rfl rfl rfl true _ q2621 (Oom.FM.Forward.toHolds _ _ q2936)
   have q2938 := Oom.fuse_left _ _ _ _ _ _ q2016 q2913 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2939 := Oom.fuse_cancel _ _ _ _ _ _ q2938 q2906 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2940 := Oom.fuse_both _ _ _ _ _ _ q2939 Oom.dotU (Int.ofNat 1) (Int.ofNat 70) (Int.negSucc 68) (@Eq.refl ℤ (Int.negSucc 68))
   have q2941 := Oom.fuse_neg _ _ _ _ _ _ q2940 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2937
   have q2942 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2906 (Oom.dot (Int.ofNat 1) q2897 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2906
     (Oom.dot (Int.ofNat 1) q2913 Oom.dotZ)))) _ q2815 q2910 q2941
   have q2943 := Oom.fuse_cancel _ _ _ _ _ _ q2022 q2906 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2944 := Oom.fuse_both _ _ _ _ _ _ q2943 Oom.dotU (Int.negSucc 69) (Int.ofNat 70) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2945 := Oom.fuse_pos _ _ _ _ _ _ q2944 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2942)
   have q2946 := Oom.fuse_left _ _ _ _ _ _ q2016 q2906 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2947 := Oom.fuse_cancel _ _ _ _ _ _ q2946 q2810 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2948 := Oom.fuse_both _ _ _ _ _ _ q2947 Oom.dotU (Int.ofNat 1) (Int.ofNat 71) (Int.negSucc 69) (@Eq.refl ℤ (Int.negSucc 69))
   have q2949 := Oom.fuse_neg _ _ _ _ _ _ q2948 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2945
   have q2950 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2810 (Oom.dot (Int.ofNat 1) q2467 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2810
     (Oom.dot (Int.ofNat 1) q2906 Oom.dotZ)))) _ q2464 q2814 q2949
   have q2951 := Oom.fuse_cancel _ _ _ _ _ _ q2022 q2810 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2952 := Oom.fuse_both _ _ _ _ _ _ q2951 Oom.dotU (Int.negSucc 70) (Int.ofNat 71) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2953 := Oom.fuse_pos _ _ _ _ _ _ q2952 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2950)
   let q2954 := Oom.L q27
   have q2955 := Oom.fuse_left _ _ _ _ _ _ q2016 q2810 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2956 := Oom.fuse_cancel _ _ _ _ _ _ q2955 q2954 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2957 := Oom.fuse_both _ _ _ _ _ _ q2956 Oom.dotU (Int.ofNat 1) (Int.ofNat 72) (Int.negSucc 70) (@Eq.refl ℤ (Int.negSucc 70))
   have q2958 := Oom.fuse_neg _ _ _ _ _ _ q2957 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2953
   have q2959 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 107) (Int.ofNat 428000000000000000000000000000000000000000000000000000000000000000000006384)
   have q2960 := Oom.fuse_cancel _ _ _ _ _ _ q2959 q220 (Int.negSucc 106) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2961 := @Eq.refl ℤ (Int.negSucc 428000000000000000000000000000000000000000000000000000000000000000000006383)
   have q2962 := Oom.fuse_both _ _ _ _ _ _ q2960 Oom.dotU (Int.negSucc 70) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058) (Int.negSucc 0) q2961
   have q2963 := Oom.fuse_pos _ _ _ _ _ _ q2962 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1282
   have q2964 := Oom.fuse_both _ _ _ _ _ _ q2869 Oom.dotU (Int.negSucc 70) (Int.ofNat 0) (Int.negSucc 70) rfl
   have q2965 := Oom.fuse_pos _ _ _ _ _ _ q2964 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2963 q1874
   have q2966 := Oom.fuse_left _ _ _ _ _ _ q2868 q1526 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2967 := Oom.fuse_cancel _ _ _ _ _ _ q2966 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2968 := Oom.fuse_both _ _ _ _ _ _ q2967 Oom.dotU (Int.negSucc 70) (Int.ofNat 0) (Int.negSucc 70) (@Eq.refl ℤ (Int.negSucc 70))
   have q2969 := Oom.fuse_pos _ _ _ _ _ _ q2968 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2965 q2558
   have q2970 := Oom.fuse_left _ _ _ _ _ _ q2016 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2971 := Oom.fuse_cancel _ _ _ _ _ _ q2970 q2954 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2972 := Oom.fuse_both _ _ _ _ _ _ q2971 Oom.dotU (Int.ofNat 1) (Int.ofNat 72) (Int.negSucc 70) (@Eq.refl ℤ (Int.negSucc 70))
   have q2973 := Oom.fuse_neg _ _ _ _ _ _ q2972 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2969
   have q2974 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2954 (Oom.dot (Int.ofNat 1) q2810 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2954
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q2463 q2958 q2973
   have q2975 := Oom.fuse_cancel _ _ _ _ _ _ q2022 q2954 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2976 := Oom.fuse_both _ _ _ _ _ _ q2975 Oom.dotU (Int.negSucc 71) (Int.ofNat 72) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2977 := Oom.fuse_pos _ _ _ _ _ _ q2976 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2974)
   let q2978 := Oom.L q28
   have q2979 := Oom.fuse_left _ _ _ _ _ _ q2016 q2954 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2980 := Oom.fuse_cancel _ _ _ _ _ _ q2979 q2978 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2981 := Oom.fuse_both _ _ _ _ _ _ q2980 Oom.dotU (Int.ofNat 0) (Int.ofNat 72) (Int.negSucc 71) (@Eq.refl ℤ (Int.negSucc 71))
   have q2982 := Oom.fuse_neg _ _ _ _ _ _ q2981 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2977
   have q2983 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2978 (Oom.dot (Int.ofNat 1) q2954 Oom.dotZ)))) _ _ (And.left q2462) q2982 (@Oom.FM.Forward.constImp _ _ q2453)
   have q2984 := Oom.fuse_cancel _ _ _ _ _ _ q2022 q2978 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2985 := Oom.fuse_both _ _ _ _ _ _ q2984 Oom.dotU (Int.negSucc 71) (Int.ofNat 72) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2986 := Oom.fuse_pos _ _ _ _ _ _ q2985 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2983)
   let q2987 := Oom.L q29
   have q2988 := Oom.fuse_left _ _ _ _ _ _ q2016 q2978 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2989 := Oom.fuse_cancel _ _ _ _ _ _ q2988 q2987 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2990 := Oom.fuse_both _ _ _ _ _ _ q2989 Oom.dotU (Int.ofNat 1) (Int.ofNat 73) (Int.negSucc 71) (@Eq.refl ℤ (Int.negSucc 71))
   have q2991 := Oom.fuse_neg _ _ _ _ _ _ q2990 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2986
   have q2992 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 107) (Int.ofNat 428000000000000000000000000000000000000000000000000000000000000000000006382)
   have q2993 := Oom.fuse_cancel _ _ _ _ _ _ q2992 q220 (Int.negSucc 106) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2994 := @Eq.refl ℤ (Int.negSucc 428000000000000000000000000000000000000000000000000000000000000000000006381)
   have q2995 := Oom.fuse_both _ _ _ _ _ _ q2993 Oom.dotU (Int.negSucc 68) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058) (Int.negSucc 0) q2994
   have q2996 := Oom.fuse_pos _ _ _ _ _ _ q2995 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1282
   have q2997 := Oom.fuse_both _ _ _ _ _ _ q2869 Oom.dotU (Int.negSucc 68) (Int.ofNat 0) (Int.negSucc 68) rfl
   have q2998 := Oom.fuse_pos _ _ _ _ _ _ q2997 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2996 q1874
   have q3001 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (4 * width SignType))
   have q3003 := fun (q2999 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (4 * width SignType)) (Oom.dot (Int.ofNat 1) (Oom.L (width SignType)) (Oom.dot (Int.ofNat 1) (Oom.L 4) Oom.dotZ)))))
     (q3000 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (4 * width SignType)) Oom.dotZ))) => And.left q3001 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _
     (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q2999) q3000
   have q3004 := Oom.fuse_left _ _ _ _ _ _ q125 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3005 := Oom.fuse_left _ _ _ _ _ _ q3004 (Oom.L (width SignType)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3006 := Oom.fuse_cancel _ _ _ _ _ _ q3005 (Oom.L (4 * width SignType)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3007 := Oom.fuse_both _ _ _ _ _ _ q3006 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q3008 := Oom.fuse_left _ _ _ _ _ _ q125 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3009 := Oom.fuse_cancel _ _ _ _ _ _ q3008 (Oom.L (width SignType)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3010 := Oom.fuse_both _ _ _ _ _ _ q3009 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3011 := Oom.fuse_cancel _ _ _ _ _ _ q113 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3012 := Oom.fuse_both _ _ _ _ _ _ q3011 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q3013 := Oom.fuse_pos _ _ _ _ _ _ q3012 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)))
   have q3014 := Oom.fuse_neg _ _ _ _ _ _ q3010 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3013
   have q3015 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width SignType)) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ width_sign)) q3014
   have q3016 := Oom.fuse_left _ _ _ _ _ _ q113 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3017 := Oom.fuse_cancel _ _ _ _ _ _ q3016 (Oom.L (width SignType)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3018 := Oom.fuse_both _ _ _ _ _ _ q3017 Oom.dotU (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 1) rfl
   have q3019 := Oom.fuse_pos _ _ _ _ _ _ q3018 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2423 (Oom.FM.Forward.toHolds _ _ q3015)
   have q3020 := Oom.fuse_neg _ _ _ _ _ _ q3007 rfl rfl rfl false false q3019
   have q3021 := Oom.FM.Forward.lift2 _ _ _ q3003 q3020 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q1189 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 3))) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl))
   have q3022 := Oom.fuse_cancel _ _ _ _ _ _ q2966 (Oom.L (4 * width SignType)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3023 := Oom.fuse_both _ _ _ _ _ _ q3022 Oom.dotU (Int.negSucc 71) (Int.ofNat 3) (Int.negSucc 68) (@Eq.refl ℤ (Int.negSucc 68))
   have q3024 := Oom.fuse_pos _ _ _ _ _ _ q3023 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2998 (Oom.FM.Forward.toHolds _ _ q3021)
   have q3025 := Oom.fuse_left _ _ _ _ _ _ q2016 (Oom.L (4 * width SignType)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3026 := Oom.fuse_cancel _ _ _ _ _ _ q3025 q2987 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3027 := Oom.fuse_both _ _ _ _ _ _ q3026 Oom.dotU (Int.ofNat 1) (Int.ofNat 73) (Int.negSucc 71) (@Eq.refl ℤ (Int.negSucc 71))
   have q3028 := Oom.fuse_neg _ _ _ _ _ _ q3027 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3024
   have q3029 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2987 (Oom.dot (Int.ofNat 1) q2978 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2987
     (Oom.dot (Int.ofNat 1) (Oom.L (4 * width SignType)) Oom.dotZ)))) _ q2461 q2991 q3028
   have q3030 := Oom.fuse_cancel _ _ _ _ _ _ q2022 q2987 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3031 := Oom.fuse_both _ _ _ _ _ _ q3030 Oom.dotU (Int.negSucc 72) (Int.ofNat 73) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3032 := Oom.fuse_pos _ _ _ _ _ _ q3031 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3029)
   have q3033 := Oom.fuse_left _ _ _ _ _ _ q2016 q2987 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3034 := Oom.fuse_cancel _ _ _ _ _ _ q3033 q2017 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3035 := Oom.fuse_both _ _ _ _ _ _ q3034 Oom.dotU (Int.ofNat 1) (Int.ofNat 74) (Int.negSucc 72) (@Eq.refl ℤ (Int.negSucc 72))
   have q3036 := Oom.fuse_neg _ _ _ _ _ _ q3035 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3032
   have q3037 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2017 (Oom.dot (Int.ofNat 1) q2028 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2017
     (Oom.dot (Int.ofNat 1) q2987 Oom.dotZ)))) _ q2025 q2460 q3036
   have q3038 := Oom.fuse_pos _ _ _ _ _ _ q2024 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3037)
   have q3039 := Oom.fuse_neg _ _ _ _ _ _ q2020 rfl rfl rfl false false q3038
   have q3040 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1994 (Oom.dot (Int.ofNat 1) q2017 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2014) q3039
   let q3042 := Oom.L (Nat.card (Fin q2) * q1993)
   let q3043 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q3042 q1683)
   have q3052 := Oom.fuse_right _ _ _ _ _ _ q113 q1680 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3053 := Oom.fuse_left _ _ _ _ _ _ q3052 q1969 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3054 := Oom.fuse_left _ _ _ _ _ _ q3053 q1994 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3055 := Oom.fuse_cancel _ _ _ _ _ _ q3054 q3042 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3056 := Oom.fuse_both _ _ _ _ _ _ q3055 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) rfl
   have q3059 := Oom.fuse_cancel _ _ _ _ _ _ q3052 q3042 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3060 := Oom.fuse_both _ _ _ _ _ _ q3059 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) rfl
   have q3063 := fun (q3041 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)) → Oom.Miss true q1684 → Oom.Miss true q3043 → Oom.Miss true q1973 → False) (q3044 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3042 (Oom.dot (Int.ofNat 1) q1994 (Oom.dot (Int.ofNat 1) q1969 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3042 Oom.dotZ)) → False)
     (q3045 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ))) (q3046 : Oom.Miss true q1684) (q3047 : Oom.Miss true q1973) (q3048 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
     (Int.ofNat 1) q1994 q1972))) => have q3050 := (fun (q3049 : Oom.Miss true q3043) => q3041 q3045 q3046 q3049 q3047 :); have q3058 := (Oom.weaken true true (Int.ofNat 1) (Int.ofNat 17) q1683 rfl q3046 :); have q3062 := (fun
     (q3051 : Oom.Holds true q3043) => have q3057 := (Oom.fuse_pos _ _ _ _ _ _ q3056 rfl rfl rfl false _ q3048 q3051 :); have q3061 := (Oom.fuse_pos _ _ _ _ _ _ q3060 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q3058 q3051 :); (q3044 q3057 q3061 :) :); (Oom.pivot _ _ q3050 q3062 :)
   let q3065 := @Oom.L (@Finset.sum (Fin q2) ℕ _ (@Finset.univ (Fin q2) (Fintype.ofFinite (Fin q2))) (fun i => q30))
   let q3066 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3065 (Oom.dot (Int.ofNat 1) q3042 Oom.dotZ))
   have q3075 := Oom.fuse_right _ _ _ _ _ _ q1953 q3042 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3076 := Oom.fuse_cancel _ _ _ _ _ _ q3075 q3065 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3077 := Oom.fuse_both _ _ _ _ _ _ q3076 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q3080 := fun (q3064 : Oom.Miss false q3066 → False) (q3067 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)) → Oom.Miss true q1684 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
     (Int.ofNat 1) q3065 q1683)) → Oom.Miss true q1973 → False) (q3068 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ))) (q3069 : Oom.Miss true q1684) (q3070 : Oom.Miss true q3043)
     (q3071 : Oom.Miss true q1973) => have q3073 := (fun (q3072 : Oom.Miss false q3066) => q3064 q3072 :); have q3079 := (fun (q3074 : Oom.Holds false q3066) => have q3078 := (Oom.fuse_pos _ _ _ _ _ _ q3077 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3070 q3074 :); (q3067 q3068 q3069 q3078 q3071 :) :); (Oom.pivot _ _ q3073 q3079 :)
   let q3082 := Oom.L q31
   let q3083 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3082 (Oom.dot (Int.ofNat 1) q3065 Oom.dotZ))
   let q3085 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q3082 q1683)
   have q3093 := Oom.fuse_right _ _ _ _ _ _ q1953 q3065 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3094 := Oom.fuse_cancel _ _ _ _ _ _ q3093 q3082 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3095 := Oom.fuse_both _ _ _ _ _ _ q3094 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q3098 := fun (q3081 : Oom.Miss false q3083 → False) (q3084 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)) → Oom.Miss true q1684 → Oom.Miss true q3085 → Oom.Miss true q1973 → False)
     (q3086 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ))) (q3087 : Oom.Miss true q1684) (q3088 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q3065 q1683)))
     (q3089 : Oom.Miss true q1973) => have q3091 := (fun (q3090 : Oom.Miss false q3083) => q3081 q3090 :); have q3097 := (fun (q3092 : Oom.Holds false q3083) => have q3096 := (Oom.fuse_pos _ _ _ _ _ _ q3095 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3088 q3092 :); (q3084 q3086 q3087 q3096 q3089 :) :); (Oom.pivot _ _ q3091 q3097 :)
   let q3101 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 65536) q1683)
   have q3109 := Oom.fuse_left _ _ _ _ _ _ q1953 q1969 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3110 := Oom.fuse_cancel _ _ _ _ _ _ q3109 (Oom.L 65536) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3111 := Oom.fuse_both _ _ _ _ _ _ q3110 Oom.dotU (Int.ofNat 2) (Int.ofNat 16) (Int.ofNat 18) rfl
   have q3116 := fun (q3099 : Oom.Miss false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) Oom.dotZ)) → False) (q3100 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 0) Oom.dotZ)) → Oom.Miss true q3101 → Oom.Miss true q3085 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 65536) q1972)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q1683) → False)
     (q3102 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ))) (q3103 : Oom.Miss true q1684) (q3104 : Oom.Miss true q3085) (q3105 : Oom.Miss true q1973) => have q3107 := (fun
     (q3106 : Oom.Miss false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) Oom.dotZ))) => q3099 q3106 :); have q3113 := (Oom.weaken true true (Int.ofNat 1) (Int.ofNat 17) q1683 rfl q3103 :); have q3115 := (fun
     (q3108 : Oom.Holds false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) Oom.dotZ))) => have q3112 := (Oom.fuse_pos _ _ _ _ _ _ q3111 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q3105 q3108 :); (q3100 q3102 (@Oom.fuse_pos _ _ _ q3101 _ q1684 (@Oom.fuse_both _ _ _ _ _ q1683 (@Oom.fuse_cancel _ _ _ q1683 _ q1683 q1953 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
     (Int.ofNat 17))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q3103 q3108) q3104 q3112 q3113 :) :); (Oom.pivot _ _ q3107 q3115 :)
   have q3117 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 65536) 16 (@Eq.refl Bool true)
   let q3119 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q32) q1683)
   have q3129 := Oom.fuse_left _ _ _ _ _ _ q3053 (Oom.L 65536) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3130 := Oom.fuse_cancel _ _ _ _ _ _ q3129 (Oom.L q32) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3131 := Oom.fuse_both _ _ _ _ _ _ q3130 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q3135 := fun (q3118 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)) → Oom.Miss true q3101 → Oom.Miss true q3085 → Oom.Miss true q3119 → False) (q3120 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q32) (Oom.dot (Int.ofNat 1) (Oom.L 65536) (Oom.dot (Int.ofNat 1) q1969 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L q32) Oom.dotZ)) → False) (q3121 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ))) (q3122 : Oom.Miss true q3101) (q3123 : Oom.Miss true q3085) (q3124 : Oom.Miss true (Oom.dot
     (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 65536) q1972))) (q3125 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q1683)) => have q3127 := (fun (q3126 : Oom.Miss true q3119) => q3118 q3121 q3122 q3123 q3126 :);
     have q3134 := (fun (q3128 : Oom.Holds true q3119) => have q3132 := (Oom.fuse_pos _ _ _ _ _ _ q3131 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3124 q3128 :); (q3120 q3132 (@Oom.fuse_pos _ _ _ _ q3119 _
     (@Oom.fuse_both _ _ _ _ _ q1683 (@Oom.fuse_cancel _ _ _ _ q1683 q1683 q3052 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q3125 q3128) :) :);
     (Oom.pivot _ _ q3127 q3134 :)
   let q3137 := Oom.L q33
   let q3138 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q3137 q1683)
   have q3147 := Oom.fuse_left _ _ _ _ _ _ q3052 q3082 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3148 := Oom.fuse_cancel _ _ _ _ _ _ q3147 q3137 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3149 := Oom.fuse_both _ _ _ _ _ _ q3148 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q3151 := Oom.fuse_left _ _ _ _ _ _ q3052 (Oom.L q32) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3152 := Oom.fuse_cancel _ _ _ _ _ _ q3151 q3137 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3153 := Oom.fuse_both _ _ _ _ _ _ q3152 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q3156 := fun (q3136 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)) → Oom.Miss true q3138 → Oom.Miss true q3101 → False) (q3139 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q3137 (Oom.dot (Int.ofNat 1) q3082 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3137 (Oom.dot (Int.ofNat 1) (Oom.L q32) Oom.dotZ))) → False) (q3140 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ))) (q3141 : Oom.Miss true q3101) (q3142 : Oom.Miss true q3085) (q3143 : Oom.Miss true q3119) => have q3145 := (fun (q3144 : Oom.Miss true q3138) =>
     q3136 q3140 q3144 q3141 :); have q3155 := (fun (q3146 : Oom.Holds true q3138) => have q3150 := (Oom.fuse_pos _ _ _ _ _ _ q3149 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3142 q3146 :);
     have q3154 := (Oom.fuse_pos _ _ _ _ _ _ q3153 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3143 q3146 :); (q3139 q3150 q3154 :) :); (Oom.pivot _ _ q3145 q3155 :)
   let q3158 := Oom.L q34
   let q3159 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3158 (Oom.dot (Int.ofNat 1) q3137 Oom.dotZ))
   have q3167 := Oom.fuse_right _ _ _ _ _ _ q1953 q3137 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3168 := Oom.fuse_cancel _ _ _ _ _ _ q3167 q3158 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3169 := Oom.fuse_both _ _ _ _ _ _ q3168 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q3172 := fun (q3157 : Oom.Miss false q3159 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)) → False) (q3160 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.ofNat 1) q3158 q1683)) → Oom.Miss true q3101 → False) (q3161 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ))) (q3162 : Oom.Miss true q3138) (q3163 : Oom.Miss true q3101) =>
     have q3165 := (fun (q3164 : Oom.Miss false q3159) => q3157 q3164 q3161 :); have q3171 := (fun (q3166 : Oom.Holds false q3159) => have q3170 := (Oom.fuse_pos _ _ _ _ _ _ q3169 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q3162 q3166 :); (q3160 q3170 q3163 :) :); (Oom.pivot _ _ q3165 q3171 :)
   have q3173 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q34))
   let q3175 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q35) q1683)
   have q3181 := Oom.fuse_left _ _ _ _ _ _ q3052 q3158 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3182 := Oom.fuse_cancel _ _ _ _ _ _ q3181 (Oom.L q35) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3183 := Oom.fuse_both _ _ _ _ _ _ q3182 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q3185 := Oom.fuse_left _ _ _ _ _ _ q3052 (Oom.L 65536) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3186 := Oom.fuse_cancel _ _ _ _ _ _ q3185 (Oom.L q35) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3187 := Oom.fuse_both _ _ _ _ _ _ q3186 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q3191 := fun (q3174 : Oom.Miss true q3175 → False) (q3176 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q35) (Oom.dot (Int.ofNat 1) q3158 Oom.dotZ))) → Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q35) (Oom.dot (Int.ofNat 1) (Oom.L 65536) Oom.dotZ))) → False) (q3177 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q3158 q1683)))
     (q3178 : Oom.Miss true q3101) => have q3189 := (fun (q3180 : Oom.Holds true q3175) => have q3184 := (Oom.fuse_pos _ _ _ _ _ _ q3183 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3177 q3180 :);
     have q3188 := (Oom.fuse_pos _ _ _ _ _ _ q3187 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3178 q3180 :); (q3176 q3184 q3188 :) :); (Oom.pivot _ _ (fun (q3179 : Oom.Miss true q3175) => q3174 q3179) q3189 :)
   have q3195 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q35))
   have q3197 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q33))
   have q3198 := And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q32))
   have q3201 := @Oom.sum_bound (Fin q2) (Fintype.ofFinite (Fin q2)) (fun i => q30)
   have q3206 := fun (q3203 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3042 (Oom.dot (Int.ofNat 1) q1994 (Oom.dot (Int.ofNat 1) q1969 Oom.dotZ))))) (q3204 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q3042 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q1993 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q3042 _ _ _ (@Oom.Order.step _ _ q1969 q1994 _ _ rfl) rfl) q3203) q3204
   let q3214 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1565 q1785)
   have q3220 := Oom.fuse_left _ _ _ _ _ _ q113 q951 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3221 := Oom.fuse_right _ _ _ _ _ _ q3220 q1526 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3222 := Oom.fuse_cancel _ _ _ _ _ _ q3221 q1565 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3223 := Oom.fuse_both _ _ _ _ _ _ q3222 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3226 := fun (q3213 : Oom.Miss false q3214 → False) (q3215 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1565 (Oom.dot (Int.ofNat 1) q951 Oom.dotZ))) → False) (q3216 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1526 (Oom.dot (Int.ofNat 1) q951 Oom.dotZ)))) => have q3218 := (fun (q3217 : Oom.Miss false q3214) => q3213 q3217 :); have q3225 := (fun (q3219 : Oom.Holds false q3214) =>
     have q3224 := (Oom.fuse_pos _ _ _ _ _ _ q3223 rfl rfl rfl false _ q3216 q3219 :); (q3215 q3224 :) :); (Oom.pivot _ _ q3218 q3225 :)
   have q3227 := Oom.combine _ _ _ q3226 (Oom.FM.Forward.lift1 _ _ q1783 q1795) (Oom.Laws.V_le _ _ (@Level.d_top c l))
   let q3244 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 108) q90 q41)
   have q3252 := Oom.fuse_nil (Int.ofNat 108) (Int.ofNat 140) (Int.ofNat 4)
   have q3253 := Oom.fuse_both _ _ _ _ _ _ q3252 q37 (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 7) rfl
   have q3254 := Oom.fuse_cancel _ _ _ _ _ _ q3253 q90 (Int.negSucc 139) (Int.ofNat 108) rfl
   have q3255 := Oom.fuse_both _ _ _ _ _ _ q3254 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 34) rfl
   have q3258 := fun (q3243 : Oom.Miss true q42 → Oom.Miss true q43 → Oom.Miss true q3244 → False) (q3245 : Oom.Miss false q94 → False) (q3246 : Oom.Miss true q42) (q3247 : Oom.Miss true q43) (q3248 : Oom.Miss true (Oom.dot
     (Int.negSucc 34) Oom.dotU (Oom.dot (Int.negSucc 7) q37 Oom.dotZ))) => have q3250 := (fun (q3249 : Oom.Miss true q3244) => q3243 q3246 q3247 q3249 :); have q3257 := (fun (q3251 : Oom.Holds true q3244) =>
     have q3256 := (Oom.fuse_pos _ _ _ _ _ _ q3255 rfl rfl rfl false _ q3248 q3251 :); (q3245 q3256 :) :); (Oom.pivot _ _ q3250 q3257 :)
   have q3266 := Oom.fuse_nil (Int.ofNat 4) (Int.negSucc 3) (Int.ofNat 4)
   have q3267 := Oom.fuse_left _ _ _ _ _ _ q3266 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3268 := Oom.fuse_cancel _ _ _ _ _ _ q3267 q90 (Int.ofNat 4) (Int.ofNat 4) rfl
   have q3269 := Oom.fuse_both _ _ _ _ _ _ q3268 Oom.dotU (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 0) rfl
   have q3271 := Oom.fuse_nil (Int.ofNat 4) (Int.negSucc 108) (Int.ofNat 1)
   have q3272 := Oom.fuse_left _ _ _ _ _ _ q3271 q37 (Int.negSucc 0) (Int.negSucc 3) rfl
   have q3273 := Oom.fuse_cancel _ _ _ _ _ _ q3272 q90 (Int.ofNat 109) (Int.ofNat 4) rfl
   have q3274 := Oom.fuse_both _ _ _ _ _ _ q3273 Oom.dotU (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     (Int.ofNat 109000000000000000000000000000000000000000000000001050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000105) rfl
   have q3278 := Oom.fuse_nil (Int.ofNat 4) (Int.ofNat 99999999999999999999999999999999999999999999999997)
     (Int.ofNat 99999999999999999999999999999999999999999999999997999999999999999999999999999999999999999999999999970000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000001)
   have q3279 := Oom.fuse_cancel _ _ _ _ _ _ q3278 q90 (Int.negSucc 99999999999999999999999999999999999999999999999996) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 0))
   have q3280 := @Eq.refl ℤ (Int.negSucc 99999999999999999999999999999999999999999999999997999999999999999999999999999999999999999999999999970000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000)
   have q3281 := Oom.fuse_both _ _ _ _ _ _ q3279 Oom.dotU (Int.negSucc 0)
     (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 0) q3280
   have q3283 := Oom.fuse_nil (Int.ofNat 4) (Int.ofNat 99999999999999999999999999999999999999999999999997) (Int.ofNat 1)
   have q3284 := Oom.fuse_left _ _ _ _ _ _ q3283 q37 (Int.negSucc 0) (Int.negSucc 3) rfl
   have q3285 := Oom.fuse_cancel _ _ _ _ _ _ q3284 q90 (Int.negSucc 99999999999999999999999999999999999999999999999996) (Int.ofNat 4) rfl
   have q3286 := Oom.fuse_both _ _ _ _ _ _ q3285 Oom.dotU (Int.negSucc 0)
     (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     (Int.negSucc 99999999999999999999999999999999999999999999999997999999999999999999999999999999999999999999999999970000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000) q3280
   have q3289 := Oom.fuse_nil (Int.ofNat 4) (Int.ofNat 32) (Int.ofNat 32000000000000000000000000000000000000000000000000320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036)
   have q3290 := Oom.fuse_cancel _ _ _ _ _ _ q3289 q90 (Int.negSucc 31) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 0))
   have q3291 := @Eq.refl ℤ (Int.negSucc 32000000000000000000000000000000000000000000000000320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035)
   have q3292 := Oom.fuse_both _ _ _ _ _ _ q3290 Oom.dotU (Int.negSucc 0)
     (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 0) q3291
   have q3294 := Oom.fuse_nil (Int.ofNat 4) (Int.ofNat 100000000000000000000000000000000000000000000000029) (Int.ofNat 1)
   have q3295 := Oom.fuse_left _ _ _ _ _ _ q3294 q37 (Int.negSucc 0) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q3296 := Oom.fuse_cancel _ _ _ _ _ _ q3295 q90 (Int.negSucc 100000000000000000000000000000000000000000000000028) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 0))
   have q3297 := @Eq.refl ℤ (Int.negSucc 100000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000290000000000000000000000000000000000000000000000000000000000000099999999999999999999999999999999999999999999999960)
   have q3298 := Oom.fuse_both _ _ _ _ _ _ q3296 Oom.dotU (Int.ofNat 17)
     (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     (Int.negSucc 100000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000290000000000000000000000000000000000000000000000000000000000000099999999999999999999999999999999999999999999999960) q3297
   have q3301 := Oom.fuse_nil (Int.ofNat 4) (Int.ofNat 33333333333333333333333333333333333333333333333379)
     (Int.ofNat 33333333333333333333333333333333333333333333333379333333333333333333333333333333333333333333333333790000000000000000000000000000000000000000000000000000000000000033333333333333333333333333333333333333333333333355)
   have q3302 := Oom.fuse_cancel _ _ _ _ _ _ q3301 q90 (Int.negSucc 33333333333333333333333333333333333333333333333378) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 0))
   have q3303 := @Eq.refl ℤ (Int.negSucc 33333333333333333333333333333333333333333333333379333333333333333333333333333333333333333333333333790000000000000000000000000000000000000000000000000000000000000033333333333333333333333333333333333333333333333354)
   have q3304 := Oom.fuse_both _ _ _ _ _ _ q3302 Oom.dotU (Int.ofNat 6)
     (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 0) q3303
   have q3306 := Oom.fuse_nil (Int.ofNat 4) (Int.ofNat 15) (Int.ofNat 15000000000000000000000000000000000000000000000000149999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999863)
   have q3307 := Oom.fuse_cancel _ _ _ _ _ _ q3306 q90 (Int.negSucc 14) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 0))
   have q3308 := @Eq.refl ℤ (Int.negSucc 15000000000000000000000000000000000000000000000000149999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999862)
   have q3309 := Oom.fuse_both _ _ _ _ _ _ q3307 Oom.dotU (Int.ofNat 38)
     (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 0) q3308
   have q3313 := fun (q3259 : Oom.Miss false q384 → Oom.Miss false q67 → Oom.Miss false q386 → Oom.Miss true q388 → False) (q3260 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 99999999999999999999999999999999999999999999999996) q90 Oom.dotZ)) → Oom.Miss false q67 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 99999999999999999999999999999999999999999999999996) q90 q41)) → Oom.Miss false q415 → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot
     (Int.negSucc 100000000000000000000000000000000000000000000000028) q90 q41)) → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot
     (Int.negSucc 33333333333333333333333333333333333333333333333378) q90 Oom.dotZ)) → Oom.Miss true q416 → Oom.Miss true q3244 → False) (q3261 : Oom.Miss true q42) (q3262 : Oom.Miss true q43) (q3263 : Oom.Miss true q3244) =>
     have q3265 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 0) q41 rfl q3261 :); have q3276 := (fun (q3264 : Oom.Miss false q384) => have q3270 := (Oom.fuse_neg (Int.ofNat 4) (Int.negSucc 3)
     (Int.ofNat 4) q386 q384 q42 q3269 rfl rfl rfl false false q3261 q3264 :); have q3275 := (Oom.fuse_neg _ _ _ _ _ _ q3274 rfl rfl rfl true _ q3262 q3264 :); (q3259 q3264 q3265 q3270 q3275 :) :); have q3287 := (Oom.weaken false true
     (Int.negSucc 99999999999999999999999999999999999999999999999997999999999999999999999999999999999999999999999999970000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000)
     (Int.ofNat 109000000000000000000000000000000000000000000000001050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000105) (Oom.dot (Int.negSucc 3) q37 Oom.dotZ) rfl q3262 :);
     have q3299 := (Oom.weaken true true
     (Int.negSucc 100000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000290000000000000000000000000000000000000000000000000000000000000099999999999999999999999999999999999999999999999960)
     (Int.ofNat 109000000000000000000000000000000000000000000000001050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000105) (Oom.dot (Int.negSucc 3) q37 Oom.dotZ) rfl q3262 :);
     have q3312 := (fun (q3277 : Oom.Holds false q384) => have q3282 := (Oom.fuse_pos _ _ _ _ _ _ q3281 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q3277 :);
     have q3288 := (Oom.fuse_pos _ _ _ _ _ _ q3286 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3287 q3277 :); have q3293 := (Oom.fuse_pos _ _ _ _ _ _ q3292 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q3277 :); have q3300 := (Oom.fuse_pos _ _ _ _ _ _ q3298 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3299 q3277 :);
     have q3305 := (Oom.fuse_pos _ _ _ _ _ _ q3304 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q3277 :); have q3310 := (Oom.fuse_pos _ _ _ _ _ _ q3309 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q3277 :); (q3260 q3282 q3265 q3288 q3293 q3300 q3305 q3310 q3263 :) :); (Oom.pivot _ _ q3276 q3312 :)
   have q3326 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100000000000000000000000000000000000000000000000001) (Int.ofNat 1)
   have q3327 := @Eq.refl ℤ (Int.negSucc 99999999999999999999999999999999999999999999999996)
   have q3328 := Oom.fuse_both _ _ _ _ _ _ q3326 q90 (Int.ofNat 4) (Int.negSucc 0) (Int.negSucc 99999999999999999999999999999999999999999999999996) q3327
   have q3329 := Oom.fuse_cancel _ _ _ _ _ _ q3328 q273 (Int.negSucc 100000000000000000000000000000000000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3330 := Oom.fuse_both _ _ _ _ _ _ q3329 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3332 := Oom.fuse_left _ _ _ _ _ _ q3326 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3333 := Oom.fuse_both _ _ _ _ _ _ q3332 q90 (Int.ofNat 4) (Int.negSucc 0) (Int.negSucc 99999999999999999999999999999999999999999999999996) q3327
   have q3334 := Oom.fuse_cancel _ _ _ _ _ _ q3333 q273 (Int.negSucc 100000000000000000000000000000000000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3335 := Oom.fuse_both _ _ _ _ _ _ q3334 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3338 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100000000000000000000000000000000000000000000000029) (Int.ofNat 1)
   have q3339 := Oom.fuse_left _ _ _ _ _ _ q3338 q37 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3340 := @Eq.refl ℤ (Int.negSucc 100000000000000000000000000000000000000000000000028)
   have q3341 := Oom.fuse_right _ _ _ _ _ _ q3339 q90 (Int.negSucc 0) (Int.negSucc 100000000000000000000000000000000000000000000000028) q3340
   have q3342 := Oom.fuse_cancel _ _ _ _ _ _ q3341 q273 (Int.negSucc 100000000000000000000000000000000000000000000000028) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3343 := Oom.fuse_both _ _ _ _ _ _ q3342 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q3345 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 33333333333333333333333333333333333333333333333379) (Int.ofNat 1)
   have q3346 := Oom.fuse_right _ _ _ _ _ _ q3345 q90 (Int.negSucc 0) (Int.negSucc 33333333333333333333333333333333333333333333333378) rfl
   have q3347 := Oom.fuse_cancel _ _ _ _ _ _ q3346 q273 (Int.negSucc 33333333333333333333333333333333333333333333333378) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3348 := Oom.fuse_both _ _ _ _ _ _ q3347 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
   have q3351 := Oom.fuse_left _ _ _ _ _ _ q113 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3352 := Oom.fuse_both _ _ _ _ _ _ q3351 q90 (Int.ofNat 109) (Int.negSucc 0) (Int.ofNat 108) rfl
   have q3353 := Oom.fuse_cancel _ _ _ _ _ _ q3352 q273 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3354 := Oom.fuse_both _ _ _ _ _ _ q3353 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3359 := fun (q3314 : Oom.Miss false q287 → False) (q3315 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 100000000000000000000000000000000000000000000000000) q273 q383)) → Oom.Miss false q67 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 100000000000000000000000000000000000000000000000000) q273 q385)) → Oom.Miss false q449 → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot
     (Int.negSucc 100000000000000000000000000000000000000000000000028) q273 q41)) → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot
     (Int.negSucc 33333333333333333333333333333333333333333333333378) q273 Oom.dotZ)) → Oom.Miss true q452 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q273 q387)) → False) (q3316 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 99999999999999999999999999999999999999999999999996) q90 Oom.dotZ))) (q3317 : Oom.Miss false q67) (q3318 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 99999999999999999999999999999999999999999999999996) q90 q41))) (q3319 : Oom.Miss false q415) (q3320 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot
     (Int.negSucc 100000000000000000000000000000000000000000000000028) q90 q41))) (q3321 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 33333333333333333333333333333333333333333333333378) q90 Oom.dotZ)))
     (q3322 : Oom.Miss true q416) (q3323 : Oom.Miss true q3244) => have q3357 := (fun (q3325 : Oom.Holds false q287) => have q3331 := (Oom.fuse_pos _ _ _ _ _ _ q3330 rfl rfl rfl false _ q3316 q3325 :);
     have q3336 := (Oom.fuse_pos _ _ _ _ _ _ q3335 rfl rfl rfl false _ q3318 q3325 :); have q3337 := (Oom.fuse_pos _ _ _ _ _ _ q466 rfl rfl rfl false _ q3319 q3325 :);
     have q3344 := (Oom.fuse_pos _ _ _ _ _ _ q3343 rfl rfl rfl true _ q3320 q3325 :); have q3349 := (Oom.fuse_pos _ _ _ _ _ _ q3348 rfl rfl rfl true _ q3321 q3325 :);
     have q3350 := (Oom.fuse_pos _ _ _ _ _ _ q481 rfl rfl rfl true _ q3322 q3325 :); have q3355 := (Oom.fuse_pos _ _ _ _ _ _ q3354 rfl rfl rfl true _ q3323 q3325 :); (q3315 q3331 q3317 q3336 q3337 q3344 q3349 q3350 q3355 :) :);
     (Oom.pivot _ _ (fun (q3324 : Oom.Miss false q287) => q3314 q3324) q3357 :)
   let q3361 := Oom.V (c.M * c.S)
   let q3362 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 10000) q3361 q301)
   have q3375 := Oom.fuse_nil (Int.ofNat 10000) (Int.ofNat 1000000000000000000000000000000000000000000000000010000) (Int.ofNat 10000)
   have q3376 := Oom.fuse_left _ _ _ _ _ _ q3375 q90 (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 40000))
   have q3377 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999)
   have q3378 := Oom.fuse_right _ _ _ _ _ _ q3376 q273 (Int.negSucc 0) (Int.negSucc 100000000000000000000000000000000000000000000000000) q3377
   have q3379 := Oom.fuse_cancel _ _ _ _ _ _ q3378 q3361 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 10000) (@Eq.refl ℤ (Int.ofNat 0))
   have q3380 := Oom.fuse_both _ _ _ _ _ _ q3379 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q3382 := Oom.fuse_left _ _ _ _ _ _ q3375 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3383 := Oom.fuse_left _ _ _ _ _ _ q3382 q90 (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 40000))
   have q3384 := Oom.fuse_right _ _ _ _ _ _ q3383 q273 (Int.negSucc 0) (Int.negSucc 100000000000000000000000000000000000000000000000000) q3377
   have q3385 := Oom.fuse_cancel _ _ _ _ _ _ q3384 q3361 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 10000) (@Eq.refl ℤ (Int.ofNat 0))
   have q3386 := Oom.fuse_both _ _ _ _ _ _ q3385 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q3388 := Oom.fuse_both _ _ _ _ _ _ q3382 q273 (Int.negSucc 27) (Int.negSucc 0) (Int.negSucc 100000000000000000000000000000000000000000000000028) rfl
   have q3389 := Oom.fuse_cancel _ _ _ _ _ _ q3388 q3361 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 10000) (@Eq.refl ℤ (Int.ofNat 0))
   have q3390 := Oom.fuse_both _ _ _ _ _ _ q3389 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 170000))
   have q3392 := Oom.fuse_nil (Int.ofNat 10000) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 30000)
   have q3393 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000001369999)
   have q3394 := Oom.fuse_both _ _ _ _ _ _ q3392 q273 (Int.negSucc 136) (Int.negSucc 0) (Int.negSucc 33333333333333333333333333333333333333333333333378) q3393
   have q3395 := Oom.fuse_cancel _ _ _ _ _ _ q3394 q3361 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 10000) (@Eq.refl ℤ (Int.ofNat 0))
   have q3396 := Oom.fuse_both _ _ _ _ _ _ q3395 Oom.dotU (Int.ofNat 18) (Int.ofNat 0) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 180000))
   have q3398 := Oom.fuse_nil (Int.ofNat 10000) (Int.ofNat 10000) (Int.ofNat 10000)
   have q3399 := Oom.fuse_left _ _ _ _ _ _ q3398 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3400 := Oom.fuse_left _ _ _ _ _ _ q3399 q90 (Int.ofNat 109) (Int.ofNat 109) rfl
   have q3401 := Oom.fuse_right _ _ _ _ _ _ q3400 q273 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3402 := Oom.fuse_cancel _ _ _ _ _ _ q3401 q3361 (Int.negSucc 9999) (Int.ofNat 10000) rfl
   have q3403 := Oom.fuse_both _ _ _ _ _ _ q3402 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q3407 := fun (q3360 : Oom.Miss false q3362 → False) (q3363 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 1000000000000000000000000000000000000000000000000009999) q3361 q383)) → Oom.Miss false q67 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 1000000000000000000000000000000000000000000000000009999) q3361 q385)) → Oom.Miss false q449 → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot
     (Int.negSucc 1000000000000000000000000000000000000000000000000009999) q3361 q450)) → Oom.Miss true (Oom.dot (Int.ofNat 18) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999) q3361 q451)) → Oom.Miss true q452 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 9999) q3361 q387)) → False) (q3364 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 100000000000000000000000000000000000000000000000000) q273 q383))) (q3365 : Oom.Miss false q67) (q3366 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 100000000000000000000000000000000000000000000000000) q273 q385))) (q3367 : Oom.Miss false q449) (q3368 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot
     (Int.negSucc 100000000000000000000000000000000000000000000000028) q273 q41))) (q3369 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 33333333333333333333333333333333333333333333333378) q273 Oom.dotZ)))
     (q3370 : Oom.Miss true q452) (q3371 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q273 q387))) => have q3373 := (fun (q3372 : Oom.Miss false q3362) => q3360 q3372 :); have q3406 := (fun
     (q3374 : Oom.Holds false q3362) => have q3381 := (Oom.fuse_pos _ _ _ _ _ _ q3380 rfl rfl rfl false _ q3364 q3374 :); have q3387 := (Oom.fuse_pos _ _ _ _ _ _ q3386 rfl rfl rfl false _ q3366 q3374 :);
     have q3391 := (Oom.fuse_pos _ _ _ _ _ _ q3390 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3368 q3374 :); have q3397 := (Oom.fuse_pos _ _ _ _ _ _ q3396 rfl rfl rfl true _ q3369 q3374 :);
     have q3404 := (Oom.fuse_pos _ _ _ _ _ _ q3403 rfl rfl rfl true _ q3371 q3374 :); (q3363 q3381 q3365 q3387 q3367 q3391 q3397 q3370 q3404 :) :); (Oom.pivot _ _ q3373 q3406 :)
   let q3409 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 10000) q529 q301)
   have q3415 := Oom.fuse_nil (Int.ofNat 10000) (Int.ofNat 1) (Int.ofNat 1)
   have q3416 := Oom.fuse_right _ _ _ _ _ _ q3415 q273 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3417 := Oom.fuse_left _ _ _ _ _ _ q3416 q3361 (Int.ofNat 1) (Int.ofNat 10000) rfl
   have q3418 := Oom.fuse_cancel _ _ _ _ _ _ q3417 q529 (Int.negSucc 0) (Int.ofNat 10000) rfl
   have q3419 := Oom.fuse_both _ _ _ _ _ _ q3418 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3422 := fun (q3408 : Oom.Miss false q3409 → False) (q3410 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q529 (Oom.dot (Int.ofNat 1) q3361 Oom.dotZ))) → False) (q3411 : Oom.Miss false q3362) =>
     have q3413 := (fun (q3412 : Oom.Miss false q3409) => q3408 q3412 :); have q3421 := (fun (q3414 : Oom.Holds false q3409) => have q3420 := (Oom.fuse_pos _ _ _ _ _ _ q3419 rfl rfl rfl false _ q3411 q3414 :); (q3410 q3420 :) :);
     (Oom.pivot _ _ q3413 q3421 :)
   let q3424 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.h) q301)
   have q3430 := Oom.fuse_right _ _ _ _ _ _ q113 q273 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3431 := Oom.fuse_left _ _ _ _ _ _ q3430 q529 (Int.ofNat 10000) (Int.ofNat 10000) rfl
   have q3432 := Oom.fuse_cancel _ _ _ _ _ _ q3431 (Oom.L c.h) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3433 := Oom.fuse_both _ _ _ _ _ _ q3432 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3436 := fun (q3423 : Oom.Miss false q3424 → False) (q3425 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.h) (Oom.dot (Int.ofNat 10000) q529 Oom.dotZ))) → False) (q3426 : Oom.Miss false q3409) =>
     have q3428 := (fun (q3427 : Oom.Miss false q3424) => q3423 q3427 :); have q3435 := (fun (q3429 : Oom.Holds false q3424) => have q3434 := (Oom.fuse_pos _ _ _ _ _ _ q3433 rfl rfl rfl false _ q3426 q3429 :); (q3425 q3434 :) :);
     (Oom.pivot _ _ q3428 q3435 :)
   have q3442 := Oom.fuse_left _ _ _ _ _ _ q3430 (Oom.L c.h) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3443 := Oom.fuse_cancel _ _ _ _ _ _ q3442 q220 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3444 := Oom.fuse_both _ _ _ _ _ _ q3443 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3448 := fun (q3437 : Oom.Miss false q302 → False) (q3438 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q220 (Oom.dot (Int.ofNat 1) (Oom.L c.h) Oom.dotZ))) → False) (q3439 : Oom.Miss false q3424) =>
     have q3446 := (fun (q3441 : Oom.Holds false q302) => have q3445 := (Oom.fuse_pos _ _ _ _ _ _ q3444 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3439 q3441 :); (q3438 q3445 :) :);
     (Oom.pivot _ _ (fun (q3440 : Oom.Miss false q302) => q3437 q3440) q3446 :)
   have q3449 := Oom.combine _ _ _ q3448 q317 (Oom.Laws.L_leRow _ _ (@Level.d_top c l))
   have q3450 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.h_eq c))
   have q3451 := Oom.fuse_right _ _ _ _ _ _ q125 q529 (Int.ofNat 10000) (Int.negSucc 9999) rfl
   have q3452 := Oom.fuse_left _ _ _ _ _ _ q3451 q1102 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3453 := Oom.fuse_cancel _ _ _ _ _ _ q3452 (Oom.L c.h) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3454 := Oom.fuse_both _ _ _ _ _ _ q3453 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3455 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
   have q3456 := Oom.fuse_right _ _ _ _ _ _ q1107 q529 (Int.ofNat 10000) (Int.negSucc 0) rfl
   have q3457 := Oom.fuse_left _ _ _ _ _ _ q3456 (Oom.L c.p) (Int.ofNat 10000) (Int.ofNat 1) rfl
   have q3458 := Oom.fuse_cancel _ _ _ _ _ _ q3457 q1102 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3459 := Oom.fuse_both _ _ _ _ _ _ q3458 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3460 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
   have q3461 := Oom.fuse_right _ _ _ _ _ _ q125 q529 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3462 := Oom.fuse_left _ _ _ _ _ _ q3461 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3463 := Oom.fuse_cancel _ _ _ _ _ _ q3462 (Oom.L c.p) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3464 := Oom.fuse_both _ _ _ _ _ _ q3463 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3465 := Oom.fuse_cancel _ _ _ _ _ _ q113 q529 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3466 := Oom.fuse_cancel _ _ _ _ _ _ q3465 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3467 := Oom.fuse_both _ _ _ _ _ _ q3466 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3468 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp :))
   have q3469 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.ofNat 1) q529 Oom.dotZ)) :) q3468
   have q3470 := Oom.fuse_pos _ _ _ _ _ _ q3467 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3469
   have q3471 := Oom.fuse_neg _ _ _ _ _ _ q3464 rfl rfl rfl false false q3470
   have q3472 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.p) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :) _ q3460 q3471
   have q3473 := Oom.fuse_cancel _ _ _ _ _ _ q3465 (Oom.L c.p) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3474 := Oom.fuse_both _ _ _ _ _ _ q3473 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3475 := Oom.fuse_pos _ _ _ _ _ _ q3474 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3472)
   have q3476 := Oom.fuse_neg _ _ _ _ _ _ q3459 rfl rfl rfl false false q3475
   have q3477 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1102 (Oom.dot (Int.ofNat 10000) (Oom.L c.p) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1103)) _ q3455 q3476
     (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ q1103 _ q676 (@Oom.fuse_cancel _ _ _ _ _ q676 q3451 q1102 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ (@Oom.fuse_pos _ _ _ _ q530 _ q1180 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.fuse_pos _ _ _ _ q108 _ q1176 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _
     (Oom.miss_neg true (Int.negSucc 0) rfl) q1145) q1151))
   have q3478 := Oom.fuse_cancel _ _ _ _ _ _ q113 q529 (Int.negSucc 9999) (Int.ofNat 10000) rfl
   have q3479 := Oom.fuse_cancel _ _ _ _ _ _ q3478 q1102 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3480 := Oom.fuse_both _ _ _ _ _ _ q3479 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3481 := Oom.fuse_pos _ _ _ _ _ _ q3480 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3477)
   have q3482 := Oom.fuse_neg _ _ _ _ _ _ q3454 rfl rfl rfl false false q3481
   have q3483 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.h) (Oom.dot (Int.ofNat 1) q1102 Oom.dotZ)))) _ q3450 q3482
   have q3484 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Scale.dp_eq c))
   have q3485 := Oom.combine _ _ _ q3422 (Oom.combine _ _ _ q3436 q3449 q3483) q3484
   let q3487 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q529 (Oom.dot (Int.negSucc 0) q3361 Oom.dotZ))
   have q3500 := Oom.fuse_right _ _ _ _ _ _ q545 q3361 (Int.negSucc 0) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
   have q3501 := Oom.fuse_cancel _ _ _ _ _ _ q3500 q529 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3502 := Oom.fuse_both _ _ _ _ _ _ q3501 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3504 := Oom.fuse_right _ _ _ _ _ _ q552 q3361 (Int.negSucc 0) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
   have q3505 := Oom.fuse_cancel _ _ _ _ _ _ q3504 q529 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3506 := Oom.fuse_both _ _ _ _ _ _ q3505 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3508 := Oom.fuse_right _ _ _ _ _ _ q557 q3361 (Int.negSucc 0) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
   have q3509 := Oom.fuse_cancel _ _ _ _ _ _ q3508 q529 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3510 := Oom.fuse_both _ _ _ _ _ _ q3509 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
   have q3512 := Oom.fuse_right _ _ _ _ _ _ q563 q3361 (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
   have q3513 := Oom.fuse_cancel _ _ _ _ _ _ q3512 q529 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3514 := Oom.fuse_both _ _ _ _ _ _ q3513 Oom.dotU (Int.ofNat 18) (Int.ofNat 0) (Int.ofNat 18) (@Eq.refl ℤ (Int.ofNat 18))
   have q3516 := Oom.fuse_right _ _ _ _ _ _ q571 q3361 (Int.negSucc 0) (Int.negSucc 9999) rfl
   have q3517 := Oom.fuse_cancel _ _ _ _ _ _ q3516 q529 (Int.negSucc 9999) (Int.ofNat 1) rfl
   have q3518 := Oom.fuse_both _ _ _ _ _ _ q3517 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3522 := fun (q3486 : Oom.Miss false q3487 → False) (q3488 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 1000000000000000000000000000000000000000000000000009999) q529 q383)) → Oom.Miss false q67 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 1000000000000000000000000000000000000000000000000009999) q529 q385)) → Oom.Miss false q449 → Oom.Miss true q532 → Oom.Miss true q533 → Oom.Miss true q452 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 9999) q529 q387)) → False) (q3489 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000009999) q3361 q383))) (q3490 : Oom.Miss false q67)
     (q3491 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000009999) q3361 q385))) (q3492 : Oom.Miss false q449) (q3493 : Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000009999) q3361 q450))) (q3494 : Oom.Miss true (Oom.dot (Int.ofNat 18) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999) q3361 q451))) (q3495 : Oom.Miss true q452) (q3496 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 9999) q3361 q387))) => have q3498 := (fun
     (q3497 : Oom.Miss false q3487) => q3486 q3497 :); have q3521 := (fun (q3499 : Oom.Holds false q3487) => have q3503 := (Oom.fuse_pos _ _ _ _ _ _ q3502 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q3489 q3499 :); have q3507 := (Oom.fuse_pos _ _ _ _ _ _ q3506 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3491 q3499 :); have q3511 := (Oom.fuse_pos _ _ _ _ _ _ q3510
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3493 q3499 :); have q3515 := (Oom.fuse_pos _ _ _ _ _ _ q3514 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3494 q3499 :);
     have q3519 := (Oom.fuse_pos _ _ _ _ _ _ q3518 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3496 q3499 :); (q3488 q3503 q3490 q3507 q3492 q3511 q3515 q3495 q3519 :) :); (Oom.pivot _ _ q3498 q3521 :)
   have q3525 := fun (q3523 : Oom.Miss false q3487) => Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.dp_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q3361 q529 _ _ rfl) q3523)
   have q3529 := fun (q1 : Nat.lt (Level.cost l) q35) => have q3194 := (fun (q3192 : Oom.Miss true q3175) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1680 _ _ q1683 rfl) q3192) :);
     have q3196 := (Oom.combine _ _ _ q3172 (And.right q3173) (Oom.combine _ _ _ q3191 q3194 q3195) :); have q3199 := (Oom.combine _ _ _ q3135 (Oom.combine _ _ _ q3156 q3196 q3197) q3198 :); have q3200 := (Oom.combine _ _ _ q3098
     (@Oom.Laws.L_leRow q31 _ (@Oom.eq_le q31 _ rfl)) (Oom.combine _ _ _ q3116 q3117 q3199) :); have q3202 := (Oom.combine _ _ _ q3080 (Oom.Laws.L_leRow _ _ q3201) q3200 :); have q3207 := (Oom.combine _ _ _ q2012 q3040
     (Oom.combine _ _ _ q3063 q3202 q3206) :); have q3208 := (Oom.combine _ _ _ q1966 (Oom.Laws.L_leRow _ _ q1967) (Oom.combine _ _ _ q1990 q1991 q3207) :); have q3209 := (Oom.combine _ _ _ q1746 (Oom.FM.Forward.lift1 _ _ q1751 q1893)
     (Oom.combine _ _ _ q1936 q1941 q3208) :); have q3210 := (Oom.combine _ _ _ q1725 (Oom.Laws.L_zeroRow _ rfl) q3209 :); have q3211 := (Oom.combine _ _ _ q1673 q1678 (Oom.combine _ _ _ q1710 q1713 q3210) :);
     have q3212 := (Oom.combine _ _ _ q1563 (Oom.combine _ _ _ q1578 q1581 q1592) (Oom.combine _ _ _ q1629 q1637 q3211) :); have q3228 := (Oom.combine _ _ _ q1520 q1524 (Oom.combine _ _ _ q1545 q3212 q3227) :);
     have q3229 := (Oom.combine _ _ _ q1447 q1450 (Oom.combine _ _ _ q1485 q1490 q3228) :); have q3230 := (Oom.combine _ _ _ q1359 q1362 (Oom.combine _ _ _ q1405 q1410 q3229) :); have q3231 := (Oom.combine _ _ _ q1060
     (Oom.FM.Forward.lift2 _ _ _ q1072 q1294 q1307) q3230 :); have q3232 := (Oom.combine _ _ _ q988 (Oom.FM.Forward.lift1 _ _ q992 q1002) q3231 :); have q3233 := (Oom.combine _ _ _ q949 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000)) q3232 :); have q3234 := (Oom.combine _ _ _ q908 (Oom.FM.Forward.lift1 _ _ q912 q923) q3233 :); have q3235 := (Oom.combine _ _ _ q819 (Oom.FM.Forward.lift1 _ _ q823 q855) q3234 :);
     have q3236 := (Oom.combine _ _ _ q766 (Oom.Laws.V_floor l.tBits) q3235 :); have q3237 := (Oom.combine _ _ _ q708 (Oom.FM.Forward.lift1 _ _ q712 q723) q3236 :); have q3238 := (Oom.combine _ _ _ q631 q284
     (Oom.combine _ _ _ q668 q317 q3237) :); have q3239 := (Oom.combine _ _ _ q578 (Oom.FM.Forward.lift1 _ _ q581 q591) q3238 :); have q3240 := (Oom.combine _ _ _ q527 (Oom.FM.Forward.lift1 _ _ q124 q218) q3239 :);
     have q3241 := (Oom.combine _ _ _ q446 q285 (Oom.combine _ _ _ q485 q299 q3240) :); have q3242 := (Oom.combine _ _ _ q88 (Oom.combine _ _ _ q105 q285 q380) (Oom.combine _ _ _ q412 q380 q3241) :);
     have q3526 := (Oom.combine _ _ _ q3407 q3485 (Oom.combine _ _ _ q3522 q3525 q3238) :); have q3527 := (Oom.combine _ _ _ q3313 q3241 (Oom.combine _ _ _ q3359 q299 q3526) :);
     (Oom.combine _ _ _ q63 q3242 (Oom.combine _ _ _ q3258 q3527 q380) :)
   exact Nat.le_of_not_gt q3529)

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
