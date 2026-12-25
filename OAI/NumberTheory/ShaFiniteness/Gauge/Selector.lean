-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Gauge.Pad

/-!
# Reading out an extra row band
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Gauge.Pad
open Filter OAI.NumberTheory.RankCircuits NSA Growth

set_option synthInstance.maxSize 4096

open Pas
variable {R J : ℕ} {K : Type} [Field K]

def eye (j k : Fin R) : Matrix (Fin R) (Fin R) K :=
  Matrix.of fun a b => if a = j ∧ b = k then 1 else 0

private theorem left (j k : Fin R) (M : Matrix (Fin R × Fin J) (Fin R × Fin J) K) (a b t) :
    ((Port.fst.infM (eye j k) : Matrix (Fin R × Fin J) _ K) * M) (a,b) t =
      if a = j then M (k,b) t else 0 := by
  by_cases h : a = j <;>
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Port.infM,Port.vary,Port.Fiber,
      Port.fst,eye,h]

private theorem right (j : Fin R) (M : Matrix (Fin R × Fin J) (Fin R × Fin J) K) (s a b) :
    (M * (Port.fst.infM (eye j j) : Matrix (Fin R × Fin J) _ K)) s (a,b) =
      if a = j then M s (a,b) else 0 := by
  by_cases h : a = j <;>
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Port.infM,Port.vary,Port.Fiber,
      Port.fst,eye,h]

variable [NeZero R]

theorem weave_val (j a : Fin R) (b : Fin J) :
    (weave j J (a,b)).val = b.val + (Equiv.swap j 0 a).val * J := by
  simp [weave, Nat.mul_comm]

def readM (J) (j r : Fin R) : Matrix (Fin R × Fin J) (Fin R × Fin J) K :=
  Port.fst.infM (eye j (Equiv.swap j 0 r))

theorem readM_rows (h : K) (j r : Fin R) :
    readM (K := K) J j r * ((Port.full (weave j J)).infM (rows h (R*J) 0)) * readM (K := K) J j 0 =
      Port.snd.infM (rows h J r.val) * readM (K := K) J j 0 := by
  unfold readM
  rw [Equiv.swap_apply_right]
  ext ⟨a,b⟩ ⟨c,d⟩
  rw [right,right,left]
  split
  · subst c
    simp [Port.infM,Port.vary,Port.Fiber,Port.full,Port.snd,rows,weave_val]
  · rfl

variable {D : Script} {g : Gauge D} (p : g.Pad)

def readSmall (j r : Fin p.R) : Op (fixed (Fin p.R)) D.K Gate :=
  Op.ofMatrix (@Transfer.Prog.read (PUnit.{1}) (fun ρ => Matrix (Fin p.R) (Fin p.R) D.K) (fun (ρ : PUnit.{1}) => @eye p.R D.K _ j (@DFunLike.coe (Equiv.Perm (Fin p.R)) (Fin p.R) (fun x => Fin p.R) _ (@Equiv.swap (Fin p.R) _ j (@OfNat.ofNat
    (Fin p.R) (nat_lit 0) (@Fin.instOfNat p.R (by
                  (set_option backward.isDefEq.respectTransparency false in
                   exact @instNeZeroNatR D g p)) (nat_lit 0)))) r)) Transfer.Prog.empty (HMatrix (fixed (Fin p.R)) (fixed (Fin p.R)) D.K) (by
                  (set_option backward.isDefEq.respectTransparency false in
                   have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                   have q2 := @Transfer.tr_std ShelfModel.Stage.first Type (Fin p.R)
                   have q3 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Fin p.R)) _ (fun i => Fin p.R) q1 q2
                   have q4 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Fin p.R)) _ (fun i => Fin p.R) q3 q2
                   have q5 := Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 D.K) _ _ q4
                   have q6 := @instNeZeroNatR D g p
                   exact Transfer.Prog.fits _ (fun ρ => Matrix (Fin p.R) (Fin p.R) D.K) (fun ρ => eye j (DFunLike.coe (Equiv.swap j 0) r)) _ (HMatrix (fixed (Fin p.R)) (fixed (Fin p.R)) D.K) _ q1 q5)))

def read (j r : Fin p.R) : D.R :=
  Op.inflate p.port (p.readSmall j r)

theorem read_good (j r) : (p.read j r).Good D.n := by
  rw [read,Op.inflate_good,readSmall]
  apply Op.Binary.good _ (Op.pure_ofMatrix _).supp
  intro x y k
  (suffices q0 : ∀ (x9 : Fin p.R), ∀ (x10 : Fin p.R), ∀ (x11 : Gate), @Or (@Eq D.K (@DFunLike.coe (Gate →₀ D.K) Gate (fun x => D.K) _ (@MonoidAlgebra.coeff D.K Gate _ (@Matrix.map (Fin p.R) (Fin p.R) D.K (MonoidAlgebra D.K Gate) (eye j
     (DFunLike.coe (Equiv.swap j 0) r)) (@MonoidAlgebra.single D.K Gate _ (@OfNat.ofNat Gate (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne))) x9 x10)) x11) 0) (@Eq D.K (@DFunLike.coe (Gate →₀ D.K) Gate
     (fun x => D.K) _ (@MonoidAlgebra.coeff D.K Gate _ (@Matrix.map (Fin p.R) (Fin p.R) D.K (MonoidAlgebra D.K Gate) (eye j (DFunLike.coe (Equiv.swap j 0) r)) (@MonoidAlgebra.single D.K Gate _ (@OfNat.ofNat Gate (nat_lit 1)
     (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne))) x9 x10)) x11) 1) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed (Fin p.R)
      have q9 := @instNeZeroNatR D g p
      let q10 := HMatrix q4 q4 D.K
      have q11 := @Transfer.Prog.models_empty ShelfModel.Stage.first
      have q12 := @Transfer.tr_std ShelfModel.Stage.first Type (Fin p.R)
      have q13 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => Fin p.R) q11 q12
      have q14 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => Fin p.R) q13 q12
      have q15 := Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 D.K) _ _ q14
      have q16 := Transfer.Prog.fits _ (fun ρ => Matrix (Fin p.R) (Fin p.R) D.K) (fun ρ => eye j (DFunLike.coe (Equiv.swap j 0) r)) _ q10 _ q11 q15
      let q17 := Transfer.Prog.read PUnit.{1} (fun ρ => Matrix (Fin p.R) (Fin p.R) D.K) (fun ρ => eye j (DFunLike.coe (Equiv.swap j 0) r)) Transfer.Prog.empty q10 q16
      let q18 : (Op q4 D.K Gate) := Op.ofMatrix q17
      have q20 := @Op.ofMatrix._proof_1 q4 D.K Gate D.field Gate.instGroup q17
      let q22 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4
      have q39 := fun (q1 : ShelfModel.Stage) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => Fin p.R) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (Fin p.R)) :);
        have q21 := (Transfer.Prog.rep_read _ _ _ _ _ q20 _ (@Transfer.Prog.models_push q1 _ _ q10 _ q17 _ _ q19 (@Transfer.Prog.rep_read q1 (PUnit.{1}) _ _ _ q10 q16 _ (@Transfer.Prog.models_empty q1))) :);
        have q23 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (opObj q4 D.K Gate) q22 q18 (fun i => ⟨PUnit.unit, Fin p.R⟩) (fun i => Matrix.map (eye j (DFunLike.coe
        (Equiv.swap j 0) r)) (MonoidAlgebra.single 1)) q19 q21 :); have q37 := (fun (q2 : ShelfModel.Sample → Fin p.R) (q3 : Rep q1 x q2) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q4 _ x _ q2 q23 q3 :); have q35 := (fun
        (q5 : ShelfModel.Sample → Fin p.R) (q6 : Rep q1 y q5) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q4 _ y _ q5 q24 q6 :); have q33 := (fun (q7 : ShelfModel.Sample → Gate) (q8 : Rep q1 k q7) =>
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Gate) (fixed Gate) _ k _ q7 q25 q8 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@Op.coeff._proof_1 q4 D.K Gate D.field q18 x y k) _ q26 :); have q28 := (Transfer.tr_eq _ _
        (Op.coeff q18 x y k) _ _ _ q27 (@Transfer.tr_std q1 D.K 0) :); have q29 := (Transfer.tr_eq _ _ (Op.coeff q18 x y k) _ _ _ q27 (@Transfer.tr_std q1 D.K 1) :); have q31 := (fun (q30 : ShelfModel.Sample) => q0 (q2 q30) (q5 q30)
        (q7 q30) :); have q32 := (Transfer.finish _ _ (Transfer.tr_or _ _ _ _ q28 q29) q31 :); (Transfer.doneBase q1 _ q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate) q33 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Fin p.R)) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Fin p.R)) q37 :)
      exact Transfer.doneClose _ _ q39); clear x y k; intro x y k)
  classical
  simp only [Matrix.map_apply,MonoidAlgebra.coeff_single,Finsupp.single_apply,eye,Matrix.of_apply]
  split_ifs <;> simp

theorem read_zero (j) : p.read j 0 = p.proj j := by
  rw [p.inflate, read]
  congr 1
  unfold readSmall
  (suffices q0 : @Eq (Matrix (Fin p.R) (Fin p.R) (MonoidAlgebra D.K Gate)) (@Matrix.map (Fin p.R) (Fin p.R) D.K (MonoidAlgebra D.K Gate) (eye j (DFunLike.coe (Equiv.swap j 0) 0)) (@MonoidAlgebra.single D.K Gate _ (@OfNat.ofNat Gate
     (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)))) (@Matrix.diagonal (Fin p.R) (MonoidAlgebra D.K Gate) inferInstance _ (fun (i : Fin p.R) => @ite (MonoidAlgebra D.K Gate) ((fun x => id x = j) i)
     (Classical.propDecidable ((fun x => id x = j) i)) (@OfNat.ofNat (MonoidAlgebra D.K Gate) (nat_lit 1) (@One.toOfNat1 (MonoidAlgebra D.K Gate)
     (@MonoidAlgebra.one D.K Gate _ DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne))) 0)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q1 := fixed (Fin p.R)
      have q2 := @instNeZeroNatR D g p
      let q3 := HMatrix q1 q1 D.K
      have q4 := @Transfer.Prog.models_empty ShelfModel.Stage.first
      have q5 := @Transfer.tr_std ShelfModel.Stage.first Type (Fin p.R)
      have q6 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q1 _ (fun i => Fin p.R) q4 q5
      have q7 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q1 _ (fun i => Fin p.R) q6 q5
      have q8 := Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 D.K) _ _ q7
      have q9 := Transfer.Prog.fits _ (fun ρ => Matrix (Fin p.R) (Fin p.R) D.K) (fun ρ => eye j (DFunLike.coe (Equiv.swap j 0) 0)) _ q3 _ q4 q8
      let q10 := Transfer.Prog.read PUnit.{1} (fun ρ => Matrix (Fin p.R) (Fin p.R) D.K) (fun ρ => eye j (DFunLike.coe (Equiv.swap j 0) 0)) Transfer.Prog.empty q3 q9
      have q11 := @Op.ofMatrix._proof_1 q1 D.K Gate D.field Gate.instGroup q10
      have q12 := Transfer.Prog.rep_read _ _ _ _ _ q11 _ (@Transfer.Prog.models_push _ _ _ q3 _ q10 _ _ q6 (@Transfer.Prog.rep_read _ (PUnit.{1}) _ _ _ q3 q9 _ q4))
      let q13 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q1
      let q14 := iid q1
      have q15 := @Op.block._proof_1 q1 (Fin p.R) q14 j
      let q16 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Fin p.R)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x = j) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Fin p.R) (Arr q1 q1) q13 q14) (IPred q1) q15
      have q17 := @Op.mask._proof_1 q1 D.K Gate D.field Gate.instGroup (instHIdxFixedOfFintypeOfDecidableEq (Fin p.R)) q16
      have q18 := @instHIdxFixedOfFintypeOfDecidableEq._proof_2 (Fin p.R) (instDecidableEqFin p.R)
      have q19 := Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj q1) _ idxDec _ (fun i => inferInstance) q6 (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q4)
      have q20 := Transfer.Prog.rep_read _ _ _ _ _ (iid._proof_1 q1) _ q6
      have q21 := @Transfer.Prog.models_push ShelfModel.Stage.first ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Fin p.R) (Arr q1 q1) q13 q14 (fun i => ⟨PUnit.unit, Fin p.R⟩) (fun i => id) q6 q20
      have q22 := Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred q1) _ q16 _ (fun i x => id x = j) q19 (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q21)
      have q23 := Transfer.tr_eq _ _ (Op.ofMatrix q10) (Op.block q14 j) _ _ q12 (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q22)
      exact Transfer.finish _ _ q23 (fun (q24 : ShelfModel.Sample) => q0)))
  classical
  apply Matrix.ext; intro x y
  simp [eye, Matrix.diagonal_apply]
  split_ifs <;> simp_all
  rfl

theorem read_big (j r) :
    D.lift (p.read j r) * (p.big j).G 0 * D.lift (p.proj j) =
      g.G r.val * D.lift (p.proj j) := by
  have pf : hpSub p.pair hpFst = p.port := hpPair_fst p.orth
  have ps : hpSub p.pair hpSnd = g.port := hpPair_snd p.orth
  rw [←p.read_zero]
  funext σ
  simp only [Pi.mul_apply,Script.lift_apply,G,read,big]
  rw [←pf,←ps]
  simp only [Op.inflate_subport, ← Op.inflate_mul]
  congr 1
  simp only [readSmall,Gmat,Op.inflate_ofMatrix, ← Op.ofMatrix_mul]
  congr 1
  (suffices q0 : ∀ (capture : ℕ), @Eq (Matrix (Fin p.R × Fin capture) (Fin p.R × Fin capture) D.K) (@HMul.hMul (Matrix (Fin p.R × Fin capture) (Fin p.R × Fin capture) D.K) (Matrix (Fin p.R × Fin capture) (Fin p.R × Fin capture) D.K) (Matrix
     (Fin p.R × Fin capture) (Fin p.R × Fin capture) D.K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (Fin p.R × Fin capture) (Fin p.R × Fin capture) (Fin p.R × Fin capture) D.K (@inferInstance (Fintype (Fin p.R × Fin capture))
     (@instFintypeProd (Fin p.R) (Fin capture) inferInstance inferInstance)) _ _) (@HMul.hMul (Matrix (Fin p.R × Fin capture) (Fin p.R × Fin capture) D.K) (Matrix (Fin p.R × Fin capture) (Fin p.R × Fin capture) D.K) (Matrix
     (Fin p.R × Fin capture) (Fin p.R × Fin capture) D.K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (Fin p.R × Fin capture) (Fin p.R × Fin capture) (Fin p.R × Fin capture) D.K (@inferInstance (Fintype (Fin p.R × Fin capture))
     (@instFintypeProd (Fin p.R) (Fin capture) inferInstance inferInstance)) _ _) (Port.infM Port.fst (eye j (DFunLike.coe (Equiv.swap j 0) r))) (Port.infM (Port.full (weave j capture)) (rows
     (h { theta := g.theta, unit := g.unit, arch := g.arch, J := std p.R * g.J, port := hpSub (pair p) (hpFull (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin p.R × Fin ρ.2 ≃ Fin (p.R * ρ.2)) (fun ρ => weave j ρ.2)
            (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty g.4) (HEquiv (ProdObj (fixed (Fin p.R)) (HFin g.J)) (HFin (std p.R * g.J))) (big._proof_2 p j))), fits := big._proof_3 p } σ) (p.R * capture) 0)))
     (Port.infM Port.fst (eye j (DFunLike.coe (Equiv.swap j 0) 0)))) (@HMul.hMul (Matrix (Fin p.R × Fin capture) (Fin p.R × Fin capture) D.K) (Matrix (Fin p.R × Fin capture) (Fin p.R × Fin capture) D.K) (Matrix (Fin p.R × Fin capture)
     (Fin p.R × Fin capture) D.K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (Fin p.R × Fin capture) (Fin p.R × Fin capture) (Fin p.R × Fin capture) D.K (@inferInstance (Fintype (Fin p.R × Fin capture)) (@instFintypeProd (Fin p.R)
     (Fin capture) inferInstance inferInstance)) _ _) (Port.infM Port.snd (rows (h g σ) capture r.val)) (Port.infM Port.fst (eye j (DFunLike.coe (Equiv.swap j 0) 0)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed (Fin p.R)
      let q5 := HFin g.J
      let q6 := ProdObj q4 q5
      let q7 := HMatrix q6 q6 D.K
      have q8 := @instNeZeroNatR D g p
      let q9 := HMatrix q4 q4 D.K
      have q10 := @Transfer.Prog.models_empty ShelfModel.Stage.first
      have q11 := @Transfer.tr_std ShelfModel.Stage.first Type (Fin p.R)
      let q12 := GermKit.U.standard Type
      have q13 := Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q4 _ (fun i => Fin p.R) q10 q11
      have q14 := Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q4 _ (fun i => Fin p.R) q13 q11
      have q15 := Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 D.K) _ _ q14
      have q16 := Transfer.Prog.fits _ (fun ρ => Matrix (Fin p.R) (Fin p.R) D.K) (fun ρ => eye j (DFunLike.coe (Equiv.swap j 0) r)) _ q9 _ q10 q15
      let q17 := Transfer.Prog.read PUnit.{1} (fun ρ => Matrix (Fin p.R) (Fin p.R) D.K) (fun ρ => eye j (DFunLike.coe (Equiv.swap j 0) r)) Transfer.Prog.empty q9 q16
      let q18 : (Obj.El q7) := hpInflate hpFst q17
      let q19 := std p.R * g.J
      let q20 := HFin q19
      have q21 := @big._proof_2 D g p j
      let q22 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin p.R × Fin ρ.2 ≃ Fin (p.R * ρ.2)) (fun ρ => weave j ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty g.J) (HEquiv q6 q20) q21
      let q23 := hpFull q22
      have q24 := @unit D g
      have q25 := @arch D g
      have q26 := @big._proof_3 D g p
      let q27 := std (h { theta := g.theta, unit := q24, arch := q25, J := q19, port := hpSub (pair p) q23, fits := q26 } σ)
      let q28 := HMatrix q20 q20 D.K
      have q29 := @Gmat._proof_1 D.K D.field q19 q27 (std 0)
      let q30 := Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × D.K) × ℕ) × ℕ) (fun ρ => Matrix (Fin ρ.1.2) (Fin ρ.1.2) D.K) (fun ρ => rows ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × D.K) × ℕ) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push ((_ : PUnit.{1}) × D.K) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => D.K) (fixed D.K) Transfer.Prog.empty q27) q19) (std 0)) q28 q29
      let q31 := hpInflate q23 q30
      let q32 := q18 * q31
      have q33 := Transfer.Prog.fits _ (fun ρ => Matrix (Fin p.R) (Fin p.R) D.K) (fun ρ => eye j (DFunLike.coe (Equiv.swap j 0) 0)) _ q9 _ q10 q15
      let q34 := Transfer.Prog.read PUnit.{1} (fun ρ => Matrix (Fin p.R) (Fin p.R) D.K) (fun ρ => eye j (DFunLike.coe (Equiv.swap j 0) 0)) Transfer.Prog.empty q9 q33
      let q35 : (Obj.El q7) := hpInflate hpFst q34
      have q36 := @HMatrix.mul._proof_1 q6 q6 q6 D.K Field.toSemifield.toDivisionSemiring.toSemiring instHIdxProdObj q32 q35
      have q45 := @instHIdxProdObj._proof_1 q4 q5 (instHIdxFixedOfFintypeOfDecidableEq (Fin p.R)) (instHIdxHFin g.J)
      have q46 := @instHIdxFixedOfFintypeOfDecidableEq._proof_1 (Fin p.R) (Fin.fintype p.R)
      have q52 := @HMatrix.mul._proof_1 q6 q6 q6 D.K Field.toSemifield.toDivisionSemiring.toSemiring instHIdxProdObj q18 q31
      have q53 := @hpInflate._proof_1 q6 q4 D.K instMulZeroClassOfSemiring.toZero hpFst q17
      have q59 := @hpInflate._proof_1 q6 q20 D.K instMulZeroClassOfSemiring.toZero q23 q30
      have q72 := @hpInflate._proof_1 q6 q4 D.K instMulZeroClassOfSemiring.toZero hpFst q34
      have q75 := @Gmat._proof_1 D.K D.field g.J (std (h g σ)) (std r.val)
      let q76 := Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × D.K) × ℕ) × ℕ) (fun ρ => Matrix (Fin ρ.1.2) (Fin ρ.1.2) D.K) (fun ρ => rows ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × D.K) × ℕ) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push ((_ : PUnit.{1}) × D.K) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => D.K) (fixed D.K) Transfer.Prog.empty (std (h g σ))) g.J) (std r.val)) (HMatrix q5 q5 D.K) q75
      let q77 : (Obj.El q7) := hpInflate hpSnd q76
      have q78 := @HMatrix.mul._proof_1 q6 q6 q6 D.K Field.toSemifield.toDivisionSemiring.toSemiring instHIdxProdObj q77 q35
      have q79 := @hpInflate._proof_1 q6 q5 D.K instMulZeroClassOfSemiring.toZero hpSnd q76
      have q94 := fun (q1 : ShelfModel.Stage) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q4 _ (fun i => Fin p.R) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (Fin p.R)) :);
        have q47 := (Transfer.Prog.rep_read _ _ _ _ _ q46 _ (@Transfer.Prog.models_empty q1) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => D.K) (fixed D.K) _ q27 _ (fun i =>
        h { theta := g.theta, unit := q24, arch := q25, J := q19, port := hpSub (pair p) q23, fits := q26 } σ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => D.K)
        (fixed D.K) _ (std (h g σ)) _ (fun i => h g σ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 D.K (h g σ)) :); have q92 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 g.J q2) => have q38 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ g.J _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q5 _ (fun i => Fin
        (q2 i)) q37 q39 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q6 _ (fun i => Fin p.R × Fin (q2 i))
        (@Transfer.Prog.models_empty q1) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q6 _ (fun i => Fin p.R × Fin (q2 i)) q42 q41 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q6 _ (fun i =>
        Fin p.R × Fin (q2 i)) q43 q41 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q4) _ idxFin _ (fun i => inferInstance) q40 q47 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _
        (instHIdxHFin._proof_1 g.J) _ q38 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q5) _ idxFin _ (fun i => inferInstance) q48 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2)
        (FintObj q6) _ idxFin _ (fun i => inferInstance) q44 (Transfer.Prog.rep_read _ _ _ _ _ q45 _ q50) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpFst._proof_1 q4 q5) _ q40 :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q12 _ q4 _ (fun i => Fin p.R) q42 (@Transfer.tr_std q1 Type (Fin p.R)) :); have q56 := (@Transfer.Prog.models_push q1 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP q6 q4) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty q6) q4) hpFst (fun i => ⟨⟨PUnit.unit, Fin p.R × Fin (q2 i)⟩, Fin p.R⟩) (fun i => Port.fst) q55 q54 :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 D.K) q9 _ q17 _ (fun i => eye j (DFunLike.coe (Equiv.swap j 0) r)) q56 (@Transfer.Prog.rep_read q1 (PUnit.{1}) _ _ _ q9 q16 _
        (@Transfer.Prog.models_empty q1)) :); have q58 := (@Transfer.Prog.models_push q1 ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 D.K) q7 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj q6) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty q6) q6) q6) idxFin) q18 (fun i => ⟨⟨⟨⟨PUnit.unit, Fin p.R × Fin (q2 i)⟩, Fin p.R × Fin (q2 i)⟩, Fin p.R × Fin (q2 i)⟩, inferInstance⟩) (fun i =>
        Port.infM Port.fst (eye j (DFunLike.coe (Equiv.swap j 0) r))) q51 (Transfer.Prog.rep_read _ _ _ _ _ q53 _ q57) :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (std p.R) g.J) _
        (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q19 _ (fun i => p.R * q2 i) (@Transfer.Prog.models_empty q1) q60 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q20 _ (fun i =>
        Fin (p.R * q2 i)) q42 q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpFull._proof_1 q6 q20 q22) _ (@Transfer.Prog.models_push q1 _ _ _ _ q22 _ _ q63 (@Transfer.Prog.rep_read q1 _ _ _ _ _ q21 _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ g.J _ q2 (@Transfer.Prog.models_empty q1) q3))) :); have q65 := (@Transfer.Prog.models_push q1 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP q6 q20)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty q6) q20) q23 (fun i => ⟨⟨PUnit.unit, Fin p.R × Fin (q2 i)⟩, Fin (p.R * q2 i)⟩) (fun i =>
        Port.full (weave j (q2 i))) q63 q64 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q19 _ (fun i => p.R * q2 i) q66 q60 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std 0) _ (fun i =>
        0) q67 (@Transfer.tr_std q1 ℕ 0) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 D.K) q28 _ q30 _ (fun i => rows
        (h { theta := g.theta, unit := q24, arch := q25, J := q19, port := hpSub (pair p) q23, fits := q26 } σ) (p.R * q2 i) 0) q65 (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q68) :); have q70 := (@Transfer.Prog.models_push q1
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 D.K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 D.K) q7 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 D.K) q7 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj q6)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q12 Transfer.Prog.empty q6) q6) q6) idxFin) q18) q31 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, Fin p.R × Fin (q2 i)⟩, Fin p.R × Fin (q2 i)⟩, Fin p.R × Fin (q2 i)⟩, inferInstance⟩, Port.infM Port.fst (eye j (DFunLike.coe
        (Equiv.swap j 0) r))⟩) (fun i => Port.infM (Port.full (weave j (q2 i))) (rows (h { theta := g.theta, unit := q24, arch := q25, J := q19, port := hpSub (pair p) q23, fits := q26 } σ) (p.R * q2 i) 0)) q58
        (Transfer.Prog.rep_read _ _ _ _ _ q59 _ q69) :); have q71 := (@Transfer.Prog.models_push q1 ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 D.K) q7 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj q6) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty q6) q6) q6) idxFin) q32 (fun i => ⟨⟨⟨⟨PUnit.unit, Fin p.R × Fin (q2 i)⟩, Fin p.R × Fin (q2 i)⟩, Fin p.R × Fin (q2 i)⟩, inferInstance⟩) (fun i =>
        Port.infM Port.fst (eye j (DFunLike.coe (Equiv.swap j 0) r)) * Port.infM (Port.full (weave j (q2 i))) (rows (h { theta := g.theta, unit := q24, arch := q25, J := q19, port := hpSub (pair p) q23, fits := q26 } σ) (p.R * q2 i) 0)) q51
        (Transfer.Prog.rep_read _ _ _ _ _ q52 _ q70) :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ q72 _ (@Transfer.Prog.models_push q1 _ _ q9 _ q34 _ _ q56 (@Transfer.Prog.rep_read q1 (PUnit.{1}) _ _ _ q9 q33 _
        (@Transfer.Prog.models_empty q1))) :); have q74 := (@Transfer.Prog.models_push q1 ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 D.K) (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 D.K) q7 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 D.K) q7 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj q6) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty q6) q6) q6) idxFin) q32) q35 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, Fin p.R × Fin (q2 i)⟩, Fin p.R × Fin (q2 i)⟩, Fin p.R × Fin (q2 i)⟩, inferInstance⟩, Port.infM Port.fst
        (eye j (DFunLike.coe (Equiv.swap j 0) r)) * Port.infM (Port.full (weave j (q2 i))) (rows (h { theta := g.theta, unit := q24, arch := q25, J := q19, port := hpSub (pair p) q23, fits := q26 } σ) (p.R * q2 i) 0)⟩) (fun i =>
        Port.infM Port.fst (eye j (DFunLike.coe (Equiv.swap j 0) 0))) q71 q73 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSnd._proof_1 q4 q5) _ q40 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q5 _ (fun i =>
        Fin (q2 i)) q42 q39 :); have q82 := (@Transfer.Prog.models_push q1 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP q6 q5) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty q6) q5) hpSnd (fun i => ⟨⟨PUnit.unit, Fin p.R × Fin (q2 i)⟩, Fin (q2 i)⟩) (fun i => Port.snd) q81 q80 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ g.J _ q2 q83 q3 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std r.val) _ (fun i => r.val) q84 (@Transfer.tr_std q1 ℕ r.val) :); have q86 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.2 ρ.1.2 D.K) (HMatrix q5 q5 D.K) _ q76 _ (fun i => rows (h g σ) (q2 i) r.val) q82 (Transfer.Prog.rep_read _ _ _ _ _ q75 _ q85) :); have q87 := (@Transfer.Prog.models_push q1
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 D.K) q7 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj q6)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q12 Transfer.Prog.empty q6) q6) q6) idxFin) q77 (fun i => ⟨⟨⟨⟨PUnit.unit, Fin p.R × Fin (q2 i)⟩, Fin p.R × Fin (q2 i)⟩, Fin p.R × Fin (q2 i)⟩, inferInstance⟩) (fun i => Port.infM Port.snd (rows (h g σ) (q2 i) r.val)) q51
        (Transfer.Prog.rep_read _ _ _ _ _ q79 _ q86) :); have q88 := (@Transfer.Prog.models_push q1 ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 D.K) (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 D.K) q7 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 D.K) q7 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj q6) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty q6) q6) q6) idxFin) q77) q35 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, Fin p.R × Fin (q2 i)⟩, Fin p.R × Fin (q2 i)⟩, Fin p.R × Fin (q2 i)⟩, inferInstance⟩, Port.infM Port.snd
        (rows (h g σ) (q2 i) r.val)⟩) (fun i => Port.infM Port.fst (eye j (DFunLike.coe (Equiv.swap j 0) 0))) q87 q73 :); have q89 := (Transfer.tr_eq _ _ (q32 * q35) (q77 * q35) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q74)
        (Transfer.Prog.rep_read _ _ _ _ _ q78 _ q88) :); have q91 := (Transfer.finish _ _ q89 (fun (q90 : ShelfModel.Sample) => q0 (q2 q90)) :); (Transfer.doneBase q1 _ q91 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q92 :)
      exact Transfer.doneClose _ _ q94); intro capture)
  exact readM_rows _ j r

end OAI.NumberTheory.ShaFiniteness.Gauge.Pad
