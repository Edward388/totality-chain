/-
  ns/ZH1Cut.lean — T37 map step 2½D-H1 (piece -4k): the T-step vertical H¹ bound of ns/ZH1Bound with the one-step
  smallness 2G_t ≤ 2ν needed only for t < T. The ratios are cut to 0 from T on (0·Z ≤ 0·Z keeps the Gronwall step),
  and the products up to T do not see the cut.
    ble_of_le, ble_false, cut, cut_lt, cut_ge, cut_nn, prod_congr_lt, prod_cut, z_h1_bound_lt
  Lean 4 core plus ns/ZH1Bound. Proofs by hand.
-/
import ns.ZH1Bound

namespace ZH1Cut
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  LatticeBound LatticeStep LatticeStep2 LatticeSum2 LatticeBound2 LatticeTail4 ZH1Bound EnstGronwall

theorem ble_of_le : ∀ a b : Nat, a ≤ b → Nat.ble a b = true
  | 0, 0, _ => rfl
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => absurd h (Nat.not_succ_le_zero a)
  | a + 1, b + 1, h => ble_of_le a b (Nat.le_of_succ_le_succ h)

theorem ble_false : ∀ a b : Nat, b < a → Nat.ble a b = false
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => ble_false a b (Nat.lt_of_succ_lt_succ h)

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

/-- f cut to 0 from T on. -/
def cut (T : Nat) (f : Nat → R) (t : Nat) : R :=
  match Nat.ble (t + 1) T with
  | true => f t
  | false => K.zero

theorem cut_lt (T : Nat) (f : Nat → R) (t : Nat) (h : t < T) : cut K T f t = f t := by
  unfold cut
  rw [ble_of_le (t + 1) T h]

theorem cut_ge (T : Nat) (f : Nat → R) (t : Nat) (h : T ≤ t) : cut K T f t = K.zero := by
  unfold cut
  rw [ble_false (t + 1) T (Nat.lt_succ_of_le h)]

theorem cut_nn (T : Nat) (f : Nat → R) (hf : ∀ t, t < T → O.nn (f t)) (t : Nat) : O.nn (cut K T f t) := by
  cases Nat.lt_or_ge t T with
  | inl hl => rw [cut_lt K T f t hl]; exact hf t hl
  | inr hg => rw [cut_ge K T f t hg]; exact O.nn_zero

theorem prod_congr_lt (f g : Nat → R) : ∀ n, (∀ t, t < n → f t = g t) → prodN K f n = prodN K g n
  | 0, _ => rfl
  | n + 1, h => by
    show K.mul (f n) (prodN K f n) = K.mul (g n) (prodN K g n)
    rw [h n (Nat.lt_succ_self n), prod_congr_lt f g n (fun t ht => h t (Nat.lt_succ_of_lt ht))]

theorem prod_cut (T : Nat) (f : Nat → R) : prodN K (cut K T f) T = prodN K f T :=
  prod_congr_lt K _ _ T (fun t ht => cut_lt K T f t ht)

variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **H¹ bound of the vertical component over T steps, smallness only for t < T.** -/
theorem z_h1_bound_lt (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (κ : I → R) (a : Nat → I → V3 R) (Kc M : Nat)
    (hKM : Kc + 1 ≤ M) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (hk : ∀ q, (kv K kz q).z = K.zero)
    (st : ∀ t r, PlanarCN.StepV K h ν (wt K kz r) (a (t + 1) r) (a t r)
      (LerayProj.proj K (κ r) (kv K kz r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz)
        (fun p => add3 K (a (t + 1) p) (a t p)) (fun p => add3 K (a (t + 1) p) (a t p)) r)))
    (T : Nat)
    (hsmall : ∀ t, t < T → O.nn (K.add (K.add ν ν) (K.neg (K.add (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p)))
      (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p))))))) :
    Le K O.toCone
      (K.mul (prodN K (fun t => K.add (K.add ν ν) (K.neg (K.add (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p)))
        (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p)))))) T) (Zz K l kz (a T)))
      (K.mul (prodN K (fun t => K.add (K.add ν ν) (K.add (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p)))
        (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p))))) T) (Zz K l kz (a 0))) := by
  have hw : ∀ p, O.nn (wt K kz p) := fun p => dot3_nn K O.toCone _
  have hG : ∀ t, O.nn (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p))) := fun t =>
    O.nn_mul _ _ hh (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _
      (O.nn_add _ _ (ForceBound.lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (hw p) (dot3_nn K O.toCone _)) l)
        (O.nn_mul _ _ (O.nn_sq _)
          (ForceBound.lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l)))
      (O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 108) (RatModel.nn_cast K O.toCone (Kc + 1)))
        (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 108) (RatModel.nn_cast K O.toCone (Kc + 2))))))
  have hb : ∀ t, t < T → O.nn (K.add (K.add ν ν) (K.add (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p)))
      (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p))))) := fun t _ =>
    O.nn_add _ _ (O.nn_add _ _ hν hν) (O.nn_add _ _ (hG t) (hG t))
  have step : ∀ t, Le K O.toCone
      (K.mul (cut K T (fun t => K.add (K.add ν ν) (K.neg (K.add (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p)))
        (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p)))))) t) (Zz K l kz (a (t + 1))))
      (K.mul (cut K T (fun t => K.add (K.add ν ν) (K.add (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p)))
        (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p))))) t) (Zz K l kz (a t))) := fun t => by
    cases Nat.lt_or_ge t T with
    | inl hl =>
      rw [cut_lt K T _ t hl, cut_lt K T _ t hl]
      exact ZStep.z_step K O inv mul_inv h10 l kz hd h1 ι h ν hh κ (a t) (a (t + 1)) Kc M hKM hM hk (st t)
    | inr hg =>
      rw [cut_ge K T _ t hg, cut_ge K T _ t hg]
      refine ⟨K.zero, O.nn_zero, ?_⟩
      generalize Zz K l kz (a (t + 1)) = X
      generalize Zz K l kz (a t) = Y
      lib_ring
  have g := ZGron.ratio_gronwall K O _ _ (fun t => Zz K l kz (a t)) (cut_nn K O T _ hsmall) (cut_nn K O T _ hb) step T
  rw [prod_cut, prod_cut] at g
  exact g

end Gen
end ZH1Cut

#print axioms ZH1Cut.ble_of_le
#print axioms ZH1Cut.ble_false
#print axioms ZH1Cut.cut_lt
#print axioms ZH1Cut.cut_ge
#print axioms ZH1Cut.cut_nn
#print axioms ZH1Cut.prod_congr_lt
#print axioms ZH1Cut.prod_cut
#print axioms ZH1Cut.z_h1_bound_lt
