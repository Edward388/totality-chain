/-
  ns/ZH1DataT.lean — T37 map step 2½D-H1 (piece -4l): the vertical H¹ bound of ns/ZH1Data from the condition on the
  planar data alone. The one-step smallness 2G_t ≤ 2ν is no longer assumed: for t < T it follows from the budget
  (ZH1Data.small_of_bud), and the products are cut at T (ns/ZH1Cut).
    sum_congr_lt, sub_cut_nn, weier_final_lt, z_h1_data_t
  Lean 4 core plus ns/ZH1Data, ns/ZH1Cut. Proofs by hand.
-/
import ns.ZH1Data
import ns.ZH1Cut

namespace ZH1DataT
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  LatticeBound LatticeStep LatticeStep2 LatticeSum2 LatticeBound2 LatticeTail4 ZH1Bound EnstGronwall Enstrophy2D ZH1Cut

section Weier
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem sum_congr_lt (f g : Nat → R) : ∀ n, (∀ t, t < n → f t = g t) → ZWeier.sumN K f n = ZWeier.sumN K g n
  | 0, _ => rfl
  | n + 1, h => by
    show K.add (f n) (ZWeier.sumN K f n) = K.add (g n) (ZWeier.sumN K g n)
    rw [h n (Nat.lt_succ_self n), sum_congr_lt f g n (fun t ht => h t (Nat.lt_succ_of_lt ht))]

theorem sub_cut_nn (c : R) (y : Nat → R) (T : Nat) (hc : O.nn c) (hyc : ∀ t, t < T → O.nn (K.add c (K.neg (y t))))
    (t : Nat) : O.nn (K.add c (K.neg (cut K T y t))) := by
  cases Nat.lt_or_ge t T with
  | inl hl => rw [cut_lt K T y t hl]; exact hyc t hl
  | inr hg =>
    rw [cut_ge K T y t hg]
    have e : K.add c (K.neg K.zero) = c := by lib_ring
    rw [e]
    exact hc

/-- weier_final with the smallness c − y_t ≥ 0 only for t < T. -/
theorem weier_final_lt (c : R) (y : Nat → R) (Z0 ZT : R) (T : Nat) (hc : O.nn c) (hy : ∀ t, O.nn (y t))
    (hyc : ∀ t, t < T → O.nn (K.add c (K.neg (y t)))) (hS : O.nn (K.add c (K.neg (ZWeier.sumN K y T))))
    (hZ0 : O.nn Z0) (hZT : O.nn ZT)
    (h : Le K O.toCone (K.mul (prodN K (fun t => K.add c (K.neg (y t))) T) ZT)
      (K.mul (prodN K (fun t => K.add c (y t)) T) Z0)) :
    Le K O.toCone
      (K.mul (K.mul (K.mul (pwr K c T) (K.add c (K.neg (ZWeier.sumN K y T)))) (K.mul (pwr K c T) (K.add c (K.neg (ZWeier.sumN K y T))))) ZT)
      (K.mul (K.mul (K.mul c c) (pwr K (K.mul c c) T)) Z0) := by
  have e1 : ZWeier.sumN K (cut K T y) T = ZWeier.sumN K y T := sum_congr_lt K _ _ T (fun t ht => cut_lt K T y t ht)
  have p1 : prodN K (fun t => K.add c (K.neg (cut K T y t))) T = prodN K (fun t => K.add c (K.neg (y t))) T :=
    prod_congr_lt K _ _ T (fun t ht => by rw [cut_lt K T y t ht])
  have p2 : prodN K (fun t => K.add c (cut K T y t)) T = prodN K (fun t => K.add c (y t)) T :=
    prod_congr_lt K _ _ T (fun t ht => by rw [cut_lt K T y t ht])
  have hS' : O.nn (K.add c (K.neg (ZWeier.sumN K (cut K T y) T))) := by rw [e1]; exact hS
  have h' : Le K O.toCone (K.mul (prodN K (fun t => K.add c (K.neg (cut K T y t))) T) ZT)
      (K.mul (prodN K (fun t => K.add c (cut K T y t)) T) Z0) := by rw [p1, p2]; exact h
  have g := ZWeier.weier_final K O c (cut K T y) Z0 ZT T hc (cut_nn K O T y (fun t _ => hy t)) (sub_cut_nn K O c y T hc hyc)
    hS' hZ0 hZT h'
  rw [e1] at g
  exact g

end Weier

section Final
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **Vertical H¹ bound of the 2½D run from the planar data alone** (no one-step smallness assumed). -/
theorem z_h1_data_t (l : List I) (hl : ∀ r, r ∈ l) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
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
  have hbud := ZH1Data.hbud_gen K O ν h (K.mul (K.mul ι ι) (K.add (K.mul (castN K 108) (castN K (Kc + 1))) (K.mul (castN K 108) (castN K (Kc + 2))))) (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2)))
    (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (PlanarGlobal.Zs K (ZBridge.k2v K kz) l (fun p => Decouple25.hz K (a 0 p)))) (PlanarGlobal.Zs K (ZBridge.k2v K kz) l (fun p => Decouple25.hz K (a 0 p)))
    (fun t => lsum K (fun p => K.mul (wt K kz p) (dot3 K (NlHoriz.hz K (fun q => add3 K (a (t + 1) q) (a t q)) p)
        (NlHoriz.hz K (fun q => add3 K (a (t + 1) q) (a t q)) p))) l)
    (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p))
        (dot3 K (NlHoriz.hz K (fun q => add3 K (a (t + 1) q) (a t q)) p) (NlHoriz.hz K (fun q => add3 K (a (t + 1) q) (a t q)) p))) l)
    (fun t => Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p))) T hne hν hh hc (O.nn_sq _)
    (fun t => ZH1Data.gz_form K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p)))
    (fun t => ZH1Data.z_term_le K O h10 l hl kz hk (TriadSparse.delta K kz) ι h ν κ a hh hν hκ hκ' h0d hs1 hsw htri h2 h6 st t)
    (ZH1Data.a_sum_le K O h10 l hl kz hk (TriadSparse.delta K kz) ι h ν κ a hh hν hκ hκ' h0d hs1 hsw htri h2 h6 st T)
    hdata
  have hy : ∀ t, O.nn (K.add (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p))) (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p)))) := fun t =>
    O.nn_add _ _ (ZWeier.gz_nn K O inv l kz ι h hh Kc _) (ZWeier.gz_nn K O inv l kz ι h hh Kc _)
  have hsm := ZH1Data.small_of_bud K O (K.add ν ν) (fun t => K.add (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p))) (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p)))) hy T hbud
  exact ⟨hbud, weier_final_lt K O (K.add ν ν) (fun t => K.add (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p))) (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p))))
    (Zz K l kz (a 0)) (Zz K l kz (a T)) T (O.nn_add _ _ hν hν) hy hsm hbud (ZWeier.zz_nn K O l kz _) (ZWeier.zz_nn K O l kz _)
    (ZH1Cut.z_h1_bound_lt K O inv mul_inv h10 l kz hd h1 ι h ν hh hν κ a Kc M hKM hM hk st T hsm)⟩

end Final
end ZH1DataT

#print axioms ZH1DataT.sum_congr_lt
#print axioms ZH1DataT.sub_cut_nn
#print axioms ZH1DataT.weier_final_lt
#print axioms ZH1DataT.z_h1_data_t
