/-
  lib/WittSR.lean — T46 shared library: Witt vectors over a commutative ring up to an equivalence relation (lib/CReal's
  SRing) form again such a ring, with the coordinatewise equivalence.  This covers rings whose elements are sequences
  compared componentwise by an equivalence, such as the tilt of window 1 once its ring laws hold up to EqT.
    opS S E X        the Witt vector of the expression E at X, through Z[X_i, Y_i, Z_i] and lib/SRingEv
    op_ext_s, op_nat_s, op_sub_s, op_id_s, op_var_s     as in lib/WittAny, up to the equivalence
    wadd_s, wmul_s, wneg_s, wzero_s, wone_s, and their congruence
    wittSR           the ring of Witt vectors over S, as an SRing
  Here p = k + 2 is prime.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SRingEv
import lib.WittAny

namespace LibWittSR
open DetChain LibRing LibZp LibRingHm LibFrobRing LibGhostInt LibFrobTower LibWittFun LibWittAny LibWittVT LibCReal LibSRingEv LibWittExist

variable {k : Nat} (hp : Prime1 (k + 1)) {T : Type} (S : SRing T)

/-- **The Witt vector of the expression E at X.** -/
def opS (E : Ex) (X : V3 → Nat → T) (n : Nat) : T :=
  (evTS S hp (asg X) (3 * (n + 1))).f (wc (tw hp (3 * (n + 1))).F (Ph (tw hp (3 * (n + 1))).K k E (VV hp n)) n)

theorem ev_vv_s (X : V3 → Nat → T) (n : Nat) (j : V3) (i : Nat) (h : i < n + 1) :
    S.eqv ((evTS S hp (asg X) (3 * (n + 1))).f (VV hp n j i)) (X j i) := by
  have e := evTS_vr S hp (asg X) _ _ (cod_lt j i n h)
  rw [asg_cod] at e; exact e

theorem ev_eq_s (X : V3 → Nat → T) (n : Nat) (α : SHm (tw hp (3 * (n + 1))).K S)
    (h : ∀ j i, i < n + 1 → S.eqv (α.f (VV hp n j i)) (X j i)) (a : (tw hp (3 * (n + 1))).T) :
    S.eqv (α.f a) ((evTS S hp (asg X) (3 * (n + 1))).f a) := by
  refine tw_ext_s S hp _ α _ (fun c hc => ?_) a
  obtain ⟨j, i, hi, e⟩ := cod_sur n c hc
  rw [← e]; exact S.trans (h j i hi) (S.symm (ev_vv_s hp S X n j i hi))

theorem op_ext_s (E : Ex) (X Y : V3 → Nat → T) (n : Nat) (h : ∀ j i, i < n + 1 → S.eqv (X j i) (Y j i)) :
    S.eqv (opS hp S E X n) (opS hp S E Y n) :=
  ev_eq_s hp S Y n (evTS S hp (asg X) (3 * (n + 1))) (fun j i hi => S.trans (ev_vv_s hp S X n j i hi) (h j i hi)) _

theorem op_nat_s {R : Type} {K : CRing R} (F : FR k K) (φ : SHm K S) (E : Ex) (X : V3 → Nat → R) (hA : Adm F (Ph K k E X)) (n : Nat) :
    S.eqv (φ.f (wc F (Ph K k E X) n)) (opS hp S E (fun j i => φ.f (X j i)) n) := by
  let ψ := evT hp K (asg X) (3 * (n + 1))
  let B := tw hp (3 * (n + 1))
  have h1 : ψ.f (wc B.F (Ph B.K k E (VV hp n)) n) = wc F (Ph K k E X) n := by
    refine wc_uniq F hp _ hA (fun i => ψ.f (wc B.F (Ph B.K k E (VV hp n)) i)) n (fun m hm => ?_) n (Nat.lt_succ_self n)
    rw [← hm_ghost ψ, wc_ghost B.F hp _ (adm_vv hp n E) m]
    show ψ.f (evE B.K _ E) = evE K _ E
    rw [evE_hm]
    refine evE_ext K _ _ (fun j => ?_) E
    rw [hm_ghost]
    exact ghost_ext K k _ _ m (fun i hi => ev_vv hp K X n j i (Nat.lt_of_lt_of_le hi hm))
  rw [← h1]
  exact ev_eq_s hp S (fun j i => φ.f (X j i)) n (shcomp φ ψ) (fun j i hi => by
    show S.eqv (φ.f (ψ.f (VV hp n j i))) _
    rw [ev_vv hp K X n j i hi]; exact S.refl _) _

theorem op_sub_s (E : Ex) (G : V3 → Ex) (X : V3 → Nat → T) (n : Nat) :
    S.eqv (opS hp S E (fun j => opS hp S (G j) X) n) (opS hp S (sbE G E) X n) := by
  let B := tw hp (3 * (n + 1))
  let φ := evTS S hp (asg X) (3 * (n + 1))
  let A : V3 → Nat → B.T := fun j => wc B.F (Ph B.K k (G j) (VV hp n))
  have e : ∀ m, Ph B.K k E A m = Ph B.K k (sbE G E) (VV hp n) m := fun m =>
    (evE_ext B.K _ _ (fun j => wc_ghost B.F hp _ (adm_vv hp n (G j)) m) E).trans (evE_sb B.K _ G E).symm
  have hA : Adm B.F (Ph B.K k E A) := fun m => by rw [e m, e (m + 1)]; exact adm_vv hp n (sbE G E) m
  have h1 : wc B.F (Ph B.K k E A) n = wc B.F (Ph B.K k (sbE G E) (VV hp n)) n :=
    wc_uniq B.F hp _ (adm_vv hp n (sbE G E)) _ n (fun m _ => (wc_ghost B.F hp _ hA m).trans (e m)) n (Nat.lt_succ_self n)
  show S.eqv _ (φ.f _)
  rw [← h1]
  refine S.trans ?_ (S.symm (op_nat_s hp S B.F φ E A hA n))
  refine op_ext_s hp S E _ _ n (fun j i hi => ?_)
  show S.eqv (opS hp S (G j) X i) (φ.f (wc B.F (Ph B.K k (G j) (VV hp n)) i))
  exact S.symm (S.trans (op_nat_s hp S B.F φ (G j) (VV hp n) (adm_vv hp n (G j)) i)
    (op_ext_s hp S (G j) _ _ i (fun j' i' h' => ev_vv_s hp S X n j' i' (Nat.lt_of_lt_of_le h' hi))))

theorem op_id_s (E E' : Ex) (h : ∀ (R : Type) (K : CRing R) (ρ : V3 → R), evE K ρ E = evE K ρ E') (X : V3 → Nat → T) (n : Nat) :
    S.eqv (opS hp S E X n) (opS hp S E' X n) := by
  let B := tw hp (3 * (n + 1))
  have e : wc B.F (Ph B.K k E (VV hp n)) n = wc B.F (Ph B.K k E' (VV hp n)) n :=
    wc_uniq B.F hp _ (adm_vv hp n E') _ n (fun m _ => (wc_ghost B.F hp _ (adm_vv hp n E) m).trans (h _ B.K _)) n (Nat.lt_succ_self n)
  show S.eqv ((evTS S hp (asg X) (3 * (n + 1))).f _) ((evTS S hp (asg X) (3 * (n + 1))).f _)
  rw [e]; exact S.refl _

theorem op_var_s (j : V3) (X : V3 → Nat → T) (n : Nat) : S.eqv (opS hp S (.v j) X n) (X j n) := by
  let B := tw hp (3 * (n + 1))
  have e : wc B.F (Ph B.K k (.v j) (VV hp n)) n = VV hp n j n :=
    (wc_uniq B.F hp _ (adm_vv hp n (.v j)) (VV hp n j) n (fun _ _ => rfl) n (Nat.lt_succ_self n)).symm
  show S.eqv ((evTS S hp (asg X) (3 * (n + 1))).f _) _
  rw [e]; exact ev_vv_s hp S X n j n (Nat.lt_succ_self n)

/-! ## The operations and their laws -/

def wadd_s (a b : Nat → T) : Nat → T := opS hp S (.add (.v .x) (.v .y)) (pr a b)
def wmul_s (a b : Nat → T) : Nat → T := opS hp S (.mul (.v .x) (.v .y)) (pr a b)
def wneg_s (a : Nat → T) : Nat → T := opS hp S (.neg (.v .x)) (pr a a)
def wzero_s : Nat → T := fun _ => S.zero
def wone_s : Nat → T
  | 0 => S.one
  | _ + 1 => S.zero

def RepS (X : V3 → Nat → T) (E : Ex) (a : Nat → T) : Prop := ∀ i, S.eqv (a i) (opS hp S E X i)

theorem rep_var_s (X : V3 → Nat → T) (j : V3) : RepS hp S X (.v j) (X j) := fun i => S.symm (op_var_s hp S j X i)

theorem rep_two_s (X : V3 → Nat → T) (E A B : Ex) (a b : Nat → T) (ha : RepS hp S X A a) (hb : RepS hp S X B b) :
    RepS hp S X (sbE (prE A B) E) (opS hp S E (pr a b)) := fun i =>
  S.trans (op_ext_s hp S E (pr a b) (fun j => opS hp S (prE A B j) X) i (fun j i' _ => match j with
    | .x => ha i'
    | .y => hb i'
    | .z => hb i')) (op_sub_s hp S E (prE A B) X i)

theorem rep_add_s {X : V3 → Nat → T} {A B : Ex} {a b : Nat → T} (ha : RepS hp S X A a) (hb : RepS hp S X B b) :
    RepS hp S X (.add A B) (wadd_s hp S a b) := rep_two_s hp S X (.add (.v .x) (.v .y)) A B a b ha hb

theorem rep_mul_s {X : V3 → Nat → T} {A B : Ex} {a b : Nat → T} (ha : RepS hp S X A a) (hb : RepS hp S X B b) :
    RepS hp S X (.mul A B) (wmul_s hp S a b) := rep_two_s hp S X (.mul (.v .x) (.v .y)) A B a b ha hb

theorem rep_neg_s {X : V3 → Nat → T} {A : Ex} {a : Nat → T} (ha : RepS hp S X A a) :
    RepS hp S X (.neg A) (wneg_s hp S a) := rep_two_s hp S X (.neg (.v .x)) A A a a ha ha

theorem rep_zero_s (X : V3 → Nat → T) : RepS hp S X .zero (wzero_s S) := fun n => by
  let B := tw hp (3 * (n + 1))
  have h : B.K.zero = wc B.F (Ph B.K k .zero (VV hp n)) n :=
    wc_uniq B.F hp _ (adm_vv hp n .zero) (fun _ => B.K.zero) n (fun m _ => LibWittFV.ghost_zero B.K k m) n (Nat.lt_succ_self n)
  show S.eqv S.zero ((evTS S hp (asg X) (3 * (n + 1))).f _)
  rw [← h]; exact S.symm (evTS S hp (asg X) (3 * (n + 1))).zero

theorem rep_one_s (X : V3 → Nat → T) : RepS hp S X .one (wone_s S) := fun n => by
  let B := tw hp (3 * (n + 1))
  have h : teich B.K B.K.one n = wc B.F (Ph B.K k .one (VV hp n)) n :=
    wc_uniq B.F hp _ (adm_vv hp n .one) (teich B.K B.K.one) n (fun m _ => LibWittOps.ghost_one B.K k m) n (Nat.lt_succ_self n)
  show S.eqv (wone_s S n) ((evTS S hp (asg X) (3 * (n + 1))).f _)
  rw [← h]
  cases n with
  | zero => exact S.symm (evTS S hp (asg X) (3 * (0 + 1))).one
  | succ n => exact S.symm (evTS S hp (asg X) (3 * (n + 1 + 1))).zero

theorem rep_eq_s {X : V3 → Nat → T} {A B : Ex} {a b : Nat → T} (ha : RepS hp S X A a) (hb : RepS hp S X B b)
    (h : ∀ (R : Type) (K : CRing R) (ρ : V3 → R), evE K ρ A = evE K ρ B) (i : Nat) : S.eqv (a i) (b i) :=
  S.trans (ha i) (S.trans (op_id_s hp S A B h X i) (S.symm (hb i)))

section Laws
variable (a b c : Nat → T)

theorem rx_s : RepS hp S (tri a b c) (.v .x) a := rep_var_s hp S (tri a b c) .x
theorem ry_s : RepS hp S (tri a b c) (.v .y) b := rep_var_s hp S (tri a b c) .y
theorem rz_s : RepS hp S (tri a b c) (.v .z) c := rep_var_s hp S (tri a b c) .z

theorem ws_add_assoc (i : Nat) : S.eqv (wadd_s hp S (wadd_s hp S a b) c i) (wadd_s hp S a (wadd_s hp S b c) i) :=
  rep_eq_s hp S (rep_add_s hp S (rep_add_s hp S (rx_s hp S a b c) (ry_s hp S a b c)) (rz_s hp S a b c))
    (rep_add_s hp S (rx_s hp S a b c) (rep_add_s hp S (ry_s hp S a b c) (rz_s hp S a b c))) (fun _ K _ => K.add_assoc _ _ _) i

theorem ws_add_comm (i : Nat) : S.eqv (wadd_s hp S a b i) (wadd_s hp S b a i) :=
  rep_eq_s hp S (rep_add_s hp S (rx_s hp S a b b) (ry_s hp S a b b)) (rep_add_s hp S (ry_s hp S a b b) (rx_s hp S a b b)) (fun _ K _ => K.add_comm _ _) i

theorem ws_zero_add (i : Nat) : S.eqv (wadd_s hp S (wzero_s S) a i) (a i) :=
  rep_eq_s hp S (rep_add_s hp S (rep_zero_s hp S (tri a a a)) (rx_s hp S a a a)) (rx_s hp S a a a) (fun _ K _ => K.zero_add _) i

theorem ws_add_neg (i : Nat) : S.eqv (wadd_s hp S a (wneg_s hp S a) i) (wzero_s S i) :=
  rep_eq_s hp S (rep_add_s hp S (rx_s hp S a a a) (rep_neg_s hp S (rx_s hp S a a a))) (rep_zero_s hp S (tri a a a)) (fun _ K _ => K.add_neg _) i

theorem ws_mul_assoc (i : Nat) : S.eqv (wmul_s hp S (wmul_s hp S a b) c i) (wmul_s hp S a (wmul_s hp S b c) i) :=
  rep_eq_s hp S (rep_mul_s hp S (rep_mul_s hp S (rx_s hp S a b c) (ry_s hp S a b c)) (rz_s hp S a b c))
    (rep_mul_s hp S (rx_s hp S a b c) (rep_mul_s hp S (ry_s hp S a b c) (rz_s hp S a b c))) (fun _ K _ => K.mul_assoc _ _ _) i

theorem ws_mul_comm (i : Nat) : S.eqv (wmul_s hp S a b i) (wmul_s hp S b a i) :=
  rep_eq_s hp S (rep_mul_s hp S (rx_s hp S a b b) (ry_s hp S a b b)) (rep_mul_s hp S (ry_s hp S a b b) (rx_s hp S a b b)) (fun _ K _ => K.mul_comm _ _) i

theorem ws_one_mul (i : Nat) : S.eqv (wmul_s hp S (wone_s S) a i) (a i) :=
  rep_eq_s hp S (rep_mul_s hp S (rep_one_s hp S (tri a a a)) (rx_s hp S a a a)) (rx_s hp S a a a) (fun _ K _ => K.one_mul _) i

theorem ws_distrib (i : Nat) : S.eqv (wmul_s hp S a (wadd_s hp S b c) i) (wadd_s hp S (wmul_s hp S a b) (wmul_s hp S a c) i) :=
  rep_eq_s hp S (rep_mul_s hp S (rx_s hp S a b c) (rep_add_s hp S (ry_s hp S a b c) (rz_s hp S a b c)))
    (rep_add_s hp S (rep_mul_s hp S (rx_s hp S a b c) (ry_s hp S a b c)) (rep_mul_s hp S (rx_s hp S a b c) (rz_s hp S a b c))) (fun _ K _ => K.distrib _ _ _) i

end Laws

section Congr
variable {a a' b b' : Nat → T} (ha : ∀ i, S.eqv (a i) (a' i)) (hb : ∀ i, S.eqv (b i) (b' i))

include ha hb in
theorem wadd_congr_s (i : Nat) : S.eqv (wadd_s hp S a b i) (wadd_s hp S a' b' i) :=
  op_ext_s hp S _ _ _ i (fun j i' _ => match j with
    | .x => ha i'
    | .y => hb i'
    | .z => hb i')

include ha hb in
theorem wmul_congr_s (i : Nat) : S.eqv (wmul_s hp S a b i) (wmul_s hp S a' b' i) :=
  op_ext_s hp S _ _ _ i (fun j i' _ => match j with
    | .x => ha i'
    | .y => hb i'
    | .z => hb i')

include ha in
theorem wneg_congr_s (i : Nat) : S.eqv (wneg_s hp S a i) (wneg_s hp S a' i) :=
  op_ext_s hp S _ _ _ i (fun j i' _ => match j with
    | .x => ha i'
    | .y => ha i'
    | .z => ha i')

end Congr

/-- **The Witt vectors over S, as a commutative ring up to the coordinatewise equivalence.** -/
def wittSR : SRing (Nat → T) where
  eqv a b := ∀ i, S.eqv (a i) (b i)
  add := wadd_s hp S
  mul := wmul_s hp S
  neg := wneg_s hp S
  zero := wzero_s S
  one := wone_s S
  refl _ _ := S.refl _
  symm h i := S.symm (h i)
  trans h1 h2 i := S.trans (h1 i) (h2 i)
  add_congr h1 h2 i := wadd_congr_s hp S h1 h2 i
  mul_congr h1 h2 i := wmul_congr_s hp S h1 h2 i
  neg_congr h i := wneg_congr_s hp S h i
  add_assoc a b c i := ws_add_assoc hp S a b c i
  add_comm a b i := ws_add_comm hp S a b i
  zero_add a i := ws_zero_add hp S a i
  add_neg a i := ws_add_neg hp S a i
  mul_assoc a b c i := ws_mul_assoc hp S a b c i
  mul_comm a b i := ws_mul_comm hp S a b i
  one_mul a i := ws_one_mul hp S a i
  distrib a b c i := ws_distrib hp S a b c i

end LibWittSR

#print axioms LibWittSR.opS
#print axioms LibWittSR.ev_vv_s
#print axioms LibWittSR.ev_eq_s
#print axioms LibWittSR.op_ext_s
#print axioms LibWittSR.op_nat_s
#print axioms LibWittSR.op_sub_s
#print axioms LibWittSR.op_id_s
#print axioms LibWittSR.op_var_s
#print axioms LibWittSR.wadd_s
#print axioms LibWittSR.wmul_s
#print axioms LibWittSR.wneg_s
#print axioms LibWittSR.wzero_s
#print axioms LibWittSR.wone_s
#print axioms LibWittSR.RepS
#print axioms LibWittSR.rep_var_s
#print axioms LibWittSR.rep_two_s
#print axioms LibWittSR.rep_add_s
#print axioms LibWittSR.rep_mul_s
#print axioms LibWittSR.rep_neg_s
#print axioms LibWittSR.rep_zero_s
#print axioms LibWittSR.rep_one_s
#print axioms LibWittSR.rep_eq_s
#print axioms LibWittSR.rx_s
#print axioms LibWittSR.ry_s
#print axioms LibWittSR.rz_s
#print axioms LibWittSR.ws_add_assoc
#print axioms LibWittSR.ws_add_comm
#print axioms LibWittSR.ws_zero_add
#print axioms LibWittSR.ws_add_neg
#print axioms LibWittSR.ws_mul_assoc
#print axioms LibWittSR.ws_mul_comm
#print axioms LibWittSR.ws_one_mul
#print axioms LibWittSR.ws_distrib
#print axioms LibWittSR.wadd_congr_s
#print axioms LibWittSR.wmul_congr_s
#print axioms LibWittSR.wneg_congr_s
#print axioms LibWittSR.wittSR
