/-
  ns/ZH1Data.lean — T37 map step 2½D-H1 (piece -4j, first part): the rate G_t of ns/ZH1Bound in the form of
  ZRate.rate_sum, G_t = (h c)(Z_t + j A_t) with c = ι²·(108(Kc+1) + 108(Kc+2)) and j = iv(Kc+2)², and the
  step sums are compatible with pointwise equalities:
    gz_form, sum_congr, sum_two, le_add2
    hbud_gen  G_t = (h c)(Z_t + j A_t), Z_t ≤ Zb, Σ hν A_t ≤ Z₀, c(νThZb) + cjZ₀ ≤ ν² ⇒ the budget hypothesis of
              ZWeier.z_h1_budget
    z_h1_data the vertical H¹ bound of the 2½D run from a condition on the planar data only
    term_le_sum, small_of_bud   the budget implies the one-step smallness for t < T
    zs_hz, z_term_le, a_sum_le   the hypotheses Z_t ≤ 4Z(b₀) and Σ hν A_t ≤ Z(b₀) of hbud_gen for a run
  Lean 4 core plus ns/ZH1Final, ns/ZRate. Proofs by hand.
-/
import ns.ZH1Final
import ns.ZRate

namespace ZH1Data
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  LatticeBound LatticeStep LatticeStep2 LatticeSum2 LatticeBound2 LatticeTail4 ZH1Bound EnstGronwall Enstrophy2D

section Gen
variable {R : Type} (K : CRing R) {I : Type} (inv : R → R)

theorem gz_form (l : List I) (kz : I → Mode) (ι h : R) (Kc : Nat) (s : I → V3 R) :
    Gz K inv l kz ι h Kc s
      = K.mul (K.mul h (K.mul (K.mul ι ι) (K.add (K.mul (castN K 108) (castN K (Kc + 1))) (K.mul (castN K 108) (castN K (Kc + 2))))))
          (K.add (lsum K (fun p => K.mul (wt K kz p) (dot3 K (NlHoriz.hz K s p) (NlHoriz.hz K s p))) l)
            (K.mul (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2)))
              (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (NlHoriz.hz K s p) (NlHoriz.hz K s p))) l))) := by
  show K.mul h (K.mul (K.mul ι ι)
    (K.mul (K.add (lsum K (fun p => K.mul (wt K kz p) (dot3 K (NlHoriz.hz K s p) (NlHoriz.hz K s p))) l)
        (K.mul (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2)))
          (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (NlHoriz.hz K s p) (NlHoriz.hz K s p))) l)))
      (K.add (K.mul (castN K 108) (castN K (Kc + 1))) (K.mul (castN K 108) (castN K (Kc + 2)))))) = _
  generalize lsum K (fun p => K.mul (wt K kz p) (dot3 K (NlHoriz.hz K s p) (NlHoriz.hz K s p))) l = Z
  generalize lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (NlHoriz.hz K s p) (NlHoriz.hz K s p))) l = A
  generalize K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2)) = j
  generalize K.add (K.mul (castN K 108) (castN K (Kc + 1))) (K.mul (castN K 108) (castN K (Kc + 2))) = C
  lib_ring

theorem sum_congr (f g : Nat → R) (h : ∀ t, f t = g t) : ∀ n, ZWeier.sumN K f n = ZWeier.sumN K g n
  | 0 => rfl
  | n + 1 => by
    show K.add (f n) (ZWeier.sumN K f n) = K.add (g n) (ZWeier.sumN K g n)
    rw [h n, sum_congr f g h n]

end Gen
section Ord
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem sum_two (G : Nat → R) : ∀ n, ZWeier.sumN K (fun t => K.add (G t) (G t)) n
    = K.add (ZWeier.sumN K G n) (ZWeier.sumN K G n)
  | 0 => by show K.zero = K.add K.zero K.zero; lib_ring
  | n + 1 => by
    show K.add (K.add (G n) (G n)) (ZWeier.sumN K (fun t => K.add (G t) (G t)) n)
      = K.add (K.add (G n) (ZWeier.sumN K G n)) (K.add (G n) (ZWeier.sumN K G n))
    rw [sum_two G n]
    generalize ZWeier.sumN K G n = S
    generalize G n = g
    lib_ring

theorem le_add2 {a b c d : R} (h1 : Le K O.toCone a b) (h2 : Le K O.toCone c d) :
    Le K O.toCone (K.add a c) (K.add b d) := by
  cases h1 with
  | intro d1 e1 =>
    cases h2 with
    | intro d2 e2 =>
      refine ⟨K.add d1 d2, O.nn_add _ _ e1.1 e2.1, ?_⟩
      rw [← e1.2, ← e2.2]
      lib_ring

/-- **The budget hypothesis from the data**: if G_t = (h c)(Z_t + j A_t), Z_t ≤ Zb, Σ hν A_t ≤ Z₀ and
c(ν T h Zb) + c j Z₀ ≤ ν², then 2ν − Σ 2G_t ≥ 0. -/
theorem hbud_gen (ν h c j Zb Z0 : R) (Z A G : Nat → R) (T : Nat) (hne : ν ≠ K.zero) (hν : O.nn ν) (hh : O.nn h)
    (hc : O.nn c) (hj : O.nn j) (hG : ∀ t, G t = K.mul (K.mul h c) (K.add (Z t) (K.mul j (A t))))
    (hZ : ∀ t, Le K O.toCone (Z t) Zb)
    (hA : Le K O.toCone (ZWeier.sumN K (fun t => K.mul (K.mul h ν) (A t)) T) Z0)
    (hdata : Le K O.toCone (K.add (K.mul c (K.mul ν (K.mul (castN K T) (K.mul h Zb)))) (K.mul (K.mul c j) Z0))
      (K.mul ν ν)) :
    O.nn (K.add (K.add ν ν) (K.neg (ZWeier.sumN K (fun t => K.add (G t) (G t)) T))) := by
  have s1 : K.mul ν (ZWeier.sumN K G T)
      = K.add (K.mul c (K.mul ν (ZWeier.sumN K (fun t => K.mul h (Z t)) T)))
          (K.mul (K.mul c j) (ZWeier.sumN K (fun t => K.mul (K.mul h ν) (A t)) T)) := by
    rw [sum_congr K G _ hG T]
    exact ZRate.rate_sum K h ν c j Z A T
  have s2 := ZRate.zsum_le K O h Zb Z hh hZ T
  have s3 : Le K O.toCone (K.mul ν (ZWeier.sumN K G T))
      (K.add (K.mul c (K.mul ν (K.mul (castN K T) (K.mul h Zb)))) (K.mul (K.mul c j) Z0)) := by
    rw [s1]
    exact le_add2 K O (ZWeier.le_mul_left' K O c (ZWeier.le_mul_left' K O ν s2 hν) hc)
      (ZWeier.le_mul_left' K O (K.mul c j) hA (O.nn_mul _ _ hc hj))
  have s5 := ZRate.le_cancel K O ν (ZWeier.sumN K G T) ν hne hν (le_trans' K O.toCone _ _ _ s3 hdata)
  rw [sum_two K G T]
  have e : K.add (K.add ν ν) (K.neg (K.add (ZWeier.sumN K G T) (ZWeier.sumN K G T)))
      = K.add (K.add ν (K.neg (ZWeier.sumN K G T))) (K.add ν (K.neg (ZWeier.sumN K G T))) := by
    generalize ZWeier.sumN K G T = S
    lib_ring
  rw [e]
  exact O.nn_add _ _ s5 s5

end Ord

section Run
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem zs_hz (l : List I) (kz : I → Mode) (a a' : I → V3 R) :
    PlanarGlobal.Zs K (ZBridge.k2v K kz) l (NlHoriz.hz K (fun q => add3 K (a' q) (a q)))
      = PlanarGlobal.Zs K (ZBridge.k2v K kz) l (fun p => add3 K (Decouple25.hz K (a' p)) (Decouple25.hz K (a p))) :=
  ZBridge.lsum_congr K _ _ (fun p => congrArg (fun v => K.mul (n2 K (ZBridge.k2v K kz p)) (dot3 K v v))
    (ZBridge.hz_add K a a' p)) l

/-- The Z-term of the rate is at most 4 Z(b₀) at every step. -/
theorem z_term_le (h10 : K.one ≠ K.zero) (l : List I) (hl : ∀ r, r ∈ l) (kz : I → Mode) (hk : ∀ q, (kv K kz q).z = K.zero)
    (δ : I → I → I → R) (ι h ν : R) (κ : I → R) (a : Nat → I → V3 R) (hh : O.nn h) (hν : O.nn ν)
    (hκ : ∀ p, K.mul (κ p) (n2 K (ZBridge.k2v K kz p)) = K.one)
    (hκ' : ∀ r, K.mul (dot3 K (Embed2D.emb K (ZBridge.k2v K kz r)) (Embed2D.emb K (ZBridge.k2v K kz r))) (κ r) = K.one)
    (h0d : ∀ r, K.add (K.mul (a 0 r).x (ZBridge.k2v K kz r).x) (K.mul (a 0 r).y (ZBridge.k2v K kz r).y) = K.zero)
    (hs1 : ∀ p q r, δ q r p = δ p q r) (hsw : ∀ p q r, δ q p r = δ p q r)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ Triad K (ZBridge.k2v K kz p) (ZBridge.k2v K kz q) (ZBridge.k2v K kz r)))
    (h2 : ∀ x : R, K.add x x = K.zero → x = K.zero)
    (h6 : ∀ x : R, K.add (K.add (K.add (K.add (K.add x x) x) x) x) x = K.zero → x = K.zero)
    (st : ∀ t r, PlanarCN.StepV K h ν (wt K kz r) (a (t + 1) r) (a t r)
      (LerayProj.proj K (κ r) (kv K kz r) (Nl K l δ ι (kv K kz)
        (fun p => add3 K (a (t + 1) p) (a t p)) (fun p => add3 K (a (t + 1) p) (a t p)) r))) (t : Nat) :
    Le K O.toCone (lsum K (fun p => K.mul (wt K kz p) (dot3 K (NlHoriz.hz K (fun q => add3 K (a (t + 1) q) (a t q)) p)
        (NlHoriz.hz K (fun q => add3 K (a (t + 1) q) (a t q)) p))) l)
      (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (PlanarGlobal.Zs K (ZBridge.k2v K kz) l (fun p => Decouple25.hz K (a 0 p)))) := by
  rw [ZBridge.zh_eq K l kz hk, zs_hz K l kz (a t) (a (t + 1))]
  exact ZH1Final.zh_le K O h10 l hl kz hk δ ι h ν κ a hh hν hκ hκ' h0d hs1 hsw htri h2 h6 st t

/-- The hν-weighted A-terms of the rate sum to at most Z(b₀). -/
theorem a_sum_le (h10 : K.one ≠ K.zero) (l : List I) (hl : ∀ r, r ∈ l) (kz : I → Mode) (hk : ∀ q, (kv K kz q).z = K.zero)
    (δ : I → I → I → R) (ι h ν : R) (κ : I → R) (a : Nat → I → V3 R) (hh : O.nn h) (hν : O.nn ν)
    (hκ : ∀ p, K.mul (κ p) (n2 K (ZBridge.k2v K kz p)) = K.one)
    (hκ' : ∀ r, K.mul (dot3 K (Embed2D.emb K (ZBridge.k2v K kz r)) (Embed2D.emb K (ZBridge.k2v K kz r))) (κ r) = K.one)
    (h0d : ∀ r, K.add (K.mul (a 0 r).x (ZBridge.k2v K kz r).x) (K.mul (a 0 r).y (ZBridge.k2v K kz r).y) = K.zero)
    (hs1 : ∀ p q r, δ q r p = δ p q r) (hsw : ∀ p q r, δ q p r = δ p q r)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ Triad K (ZBridge.k2v K kz p) (ZBridge.k2v K kz q) (ZBridge.k2v K kz r)))
    (h2 : ∀ x : R, K.add x x = K.zero → x = K.zero)
    (h6 : ∀ x : R, K.add (K.add (K.add (K.add (K.add x x) x) x) x) x = K.zero → x = K.zero)
    (st : ∀ t r, PlanarCN.StepV K h ν (wt K kz r) (a (t + 1) r) (a t r)
      (LerayProj.proj K (κ r) (kv K kz r) (Nl K l δ ι (kv K kz)
        (fun p => add3 K (a (t + 1) p) (a t p)) (fun p => add3 K (a (t + 1) p) (a t p)) r))) (T : Nat) :
    Le K O.toCone (ZWeier.sumN K (fun t => K.mul (K.mul h ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p))
        (dot3 K (NlHoriz.hz K (fun q => add3 K (a (t + 1) q) (a t q)) p) (NlHoriz.hz K (fun q => add3 K (a (t + 1) q) (a t q)) p))) l)) T)
      (PlanarGlobal.Zs K (ZBridge.k2v K kz) l (fun p => Decouple25.hz K (a 0 p))) := by
  rw [sum_congr K _ (fun t => K.mul (K.mul h ν) (PlanarBudget.Adiss K (ZBridge.k2v K kz) l (fun p => Decouple25.hz K (a t p))
      (fun p => Decouple25.hz K (a (t + 1) p)))) (fun t => congrArg (K.mul (K.mul h ν)) (ZBridge.ah_eq K l kz hk (a t) (a (t + 1)))) T,
    ZRate.sum_eq K]
  exact ZH1Final.ah_sum K O h10 l hl kz hk δ ι h ν κ a hh hν hκ hκ' h0d hs1 hsw htri h2 h6 st T

end Run

section Small
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- A nonnegative term is at most the partial sum that contains it. -/
theorem term_le_sum (y : Nat → R) (hy : ∀ t, O.nn (y t)) : ∀ (T t : Nat), t < T → Le K O.toCone (y t) (ZWeier.sumN K y T)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | T + 1, t, h => by
    cases Nat.lt_or_ge t T with
    | inl hl =>
      cases term_le_sum y hy T t hl with
      | intro d e =>
        refine ⟨K.add d (y T), O.nn_add _ _ e.1 (hy T), ?_⟩
        show K.add (y t) (K.add d (y T)) = K.add (y T) (ZWeier.sumN K y T)
        rw [← e.2]
        generalize y t = a
        generalize y T = b
        lib_ring
    | inr hg =>
      have et : t = T := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [et]
      exact ⟨ZWeier.sumN K y T, ZWeier.sum_nn K O y hy T, rfl⟩

/-- The budget gives the one-step smallness: c − Σ_{s<T} y_s ≥ 0 and t < T ⇒ c − y_t ≥ 0. -/
theorem small_of_bud (c : R) (y : Nat → R) (hy : ∀ t, O.nn (y t)) (T : Nat)
    (hb : O.nn (K.add c (K.neg (ZWeier.sumN K y T)))) (t : Nat) (ht : t < T) :
    O.nn (K.add c (K.neg (y t))) := by
  cases term_le_sum K O y hy T t ht with
  | intro d e =>
    have q : K.add c (K.neg (y t)) = K.add (K.add c (K.neg (ZWeier.sumN K y T))) d := by
      rw [← e.2]
      generalize y t = a
      lib_ring
    rw [q]
    exact O.nn_add _ _ hb e.1

end Small

section Final
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **Vertical H¹ bound of the 2½D run from the data.** If the planar data satisfy
ι²C·(ν·T·h·4Z(b₀) + iv(Kc+2)²·Z(b₀)) ≤ ν² (C = 108(Kc+1) + 108(Kc+2)), then
((2ν)^T (2ν − Σ 2G_t))² · Z_T ≤ (2ν)² ((2ν)²)^T · Z_0 with 2ν − Σ 2G_t ≥ 0. -/
theorem z_h1_data (l : List I) (hl : ∀ r, r ∈ l) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (hne : ν ≠ K.zero) (κ : I → R)
    (a : Nat → I → V3 R) (Kc M : Nat)
    (hKM : Kc + 1 ≤ M) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (hk : ∀ q, (kv K kz q).z = K.zero)
    (hκ : ∀ p, K.mul (κ p) (n2 K (ZBridge.k2v K kz p)) = K.one)
    (hκ' : ∀ r, K.mul (dot3 K (Embed2D.emb K (ZBridge.k2v K kz r)) (Embed2D.emb K (ZBridge.k2v K kz r))) (κ r) = K.one)
    (h0d : ∀ r, K.add (K.mul (a 0 r).x (ZBridge.k2v K kz r).x) (K.mul (a 0 r).y (ZBridge.k2v K kz r).y) = K.zero)
    (hs1 : ∀ p q r, TriadSparse.delta K kz q r p = TriadSparse.delta K kz p q r)
    (hsw : ∀ p q r, TriadSparse.delta K kz q p r = TriadSparse.delta K kz p q r)
    (htri : ∀ p q r, TriadSparse.delta K kz p q r = K.zero ∨
      (TriadSparse.delta K kz p q r = K.one ∧ Triad K (ZBridge.k2v K kz p) (ZBridge.k2v K kz q) (ZBridge.k2v K kz r)))
    (h2 : ∀ x : R, K.add x x = K.zero → x = K.zero)
    (h6 : ∀ x : R, K.add (K.add (K.add (K.add (K.add x x) x) x) x) x = K.zero → x = K.zero)
    (st : ∀ t r, PlanarCN.StepV K h ν (wt K kz r) (a (t + 1) r) (a t r)
      (LerayProj.proj K (κ r) (kv K kz r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz)
        (fun p => add3 K (a (t + 1) p) (a t p)) (fun p => add3 K (a (t + 1) p) (a t p)) r)))
    (hsmall : ∀ t, O.nn (K.add (K.add ν ν) (K.neg (K.add (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p))) (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p)))))))
    (T : Nat)
    (hdata : Le K O.toCone
      (K.add (K.mul (K.mul (K.mul ι ι) (K.add (K.mul (castN K 108) (castN K (Kc + 1))) (K.mul (castN K 108) (castN K (Kc + 2))))) (K.mul ν (K.mul (castN K T) (K.mul h
          (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (PlanarGlobal.Zs K (ZBridge.k2v K kz) l (fun p => Decouple25.hz K (a 0 p))))))))
        (K.mul (K.mul (K.mul (K.mul ι ι) (K.add (K.mul (castN K 108) (castN K (Kc + 1))) (K.mul (castN K 108) (castN K (Kc + 2))))) (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2)))) (PlanarGlobal.Zs K (ZBridge.k2v K kz) l (fun p => Decouple25.hz K (a 0 p)))))
      (K.mul ν ν)) :
    O.nn (K.add (K.add ν ν) (K.neg (ZWeier.sumN K (fun t => K.add (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p))) (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p)))) T))) ∧
    Le K O.toCone
      (K.mul (K.mul (K.mul (pwr K (K.add ν ν) T) (K.add (K.add ν ν) (K.neg (ZWeier.sumN K (fun t => K.add (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p))) (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p)))) T))))
        (K.mul (pwr K (K.add ν ν) T) (K.add (K.add ν ν) (K.neg (ZWeier.sumN K (fun t => K.add (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p))) (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p)))) T))))) (Zz K l kz (a T)))
      (K.mul (K.mul (K.mul (K.add ν ν) (K.add ν ν)) (pwr K (K.mul (K.add ν ν) (K.add ν ν)) T)) (Zz K l kz (a 0))) := by
  have hc : O.nn (K.mul (K.mul ι ι) (K.add (K.mul (castN K 108) (castN K (Kc + 1))) (K.mul (castN K 108) (castN K (Kc + 2))))) :=
    O.nn_mul _ _ (O.nn_sq ι) (O.nn_add _ _
      (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 108) (RatModel.nn_cast K O.toCone (Kc + 1)))
      (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 108) (RatModel.nn_cast K O.toCone (Kc + 2))))
  have hbud := hbud_gen K O ν h (K.mul (K.mul ι ι) (K.add (K.mul (castN K 108) (castN K (Kc + 1))) (K.mul (castN K 108) (castN K (Kc + 2))))) (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2)))
    (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (PlanarGlobal.Zs K (ZBridge.k2v K kz) l (fun p => Decouple25.hz K (a 0 p)))) (PlanarGlobal.Zs K (ZBridge.k2v K kz) l (fun p => Decouple25.hz K (a 0 p)))
    (fun t => lsum K (fun p => K.mul (wt K kz p) (dot3 K (NlHoriz.hz K (fun q => add3 K (a (t + 1) q) (a t q)) p)
        (NlHoriz.hz K (fun q => add3 K (a (t + 1) q) (a t q)) p))) l)
    (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p))
        (dot3 K (NlHoriz.hz K (fun q => add3 K (a (t + 1) q) (a t q)) p) (NlHoriz.hz K (fun q => add3 K (a (t + 1) q) (a t q)) p))) l)
    (fun t => Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p))) T hne hν hh hc (O.nn_sq _)
    (fun t => gz_form K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p)))
    (fun t => z_term_le K O h10 l hl kz hk (TriadSparse.delta K kz) ι h ν κ a hh hν hκ hκ' h0d hs1 hsw htri h2 h6 st t)
    (a_sum_le K O h10 l hl kz hk (TriadSparse.delta K kz) ι h ν κ a hh hν hκ hκ' h0d hs1 hsw htri h2 h6 st T)
    hdata
  exact ⟨hbud, ZWeier.z_h1_budget K O inv mul_inv h10 l kz hd h1 ι h ν hh hν κ a Kc M hKM hM hk st hsmall T hbud⟩

end Final

end ZH1Data

#print axioms ZH1Data.gz_form
#print axioms ZH1Data.sum_congr
#print axioms ZH1Data.sum_two
#print axioms ZH1Data.le_add2
#print axioms ZH1Data.hbud_gen
#print axioms ZH1Data.zs_hz
#print axioms ZH1Data.z_term_le
#print axioms ZH1Data.a_sum_le
#print axioms ZH1Data.term_le_sum
#print axioms ZH1Data.small_of_bud
#print axioms ZH1Data.z_h1_data
