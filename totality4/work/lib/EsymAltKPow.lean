/-
  lib/EsymAltKPow.lean — T46 shared library: exterior and symmetric powers commute with multiplicative maps,
  and the q-binomial trace identity for every power sum.
    mm_hom, altk_hom      f multiplicative, f 1 = 1  ⇒  Lambda^k (f L) = f (Lambda^k L)
    aux_congr, aux_hom, symk_hom   the same for Sym^k
    pw_one, pw_comm       1^j = 1;  (x^m)^e = (x^e)^m
    rts_pow               the j-th powers of the Sym^N roots of [a, b] are the Sym^N roots of [a^j, b^j]
    pj_qbin               p_j(Lambda^(k+1) Sym^(n+k)) = ((ab)^tri(k))^j · p_j(Sym^(k+1) Sym^n)   for every j
                          (p_j L = tr of the entrywise j-th powers)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAltKQBin

namespace LibEsymAltKPow
open DetChain LibRing LibNewton LibTlatSymEsym LibEsymSymPow LibEsymSymPowH LibEsymAltK LibEsymSymDet
  LibEsymAltKQBin

section
variable {V : Type} (K : CRing V)

theorem mm_hom (f : V → V) (hm : ∀ x y, f (K.mul x y) = K.mul (f x) (f y)) (x : V) :
    ∀ M : List V, (M.map f).map (K.mul (f x)) = (M.map (K.mul x)).map f
  | [] => rfl
  | y :: M => by
    show K.mul (f x) (f y) :: (M.map f).map (K.mul (f x)) = f (K.mul x y) :: (M.map (K.mul x)).map f
    rw [mm_hom f hm x M, hm]

theorem altk_hom (f : V → V) (hm : ∀ x y, f (K.mul x y) = K.mul (f x) (f y)) (h1 : f K.one = K.one) :
    ∀ (L : List V) (k : Nat), altk K (L.map f) k = (altk K L k).map f
  | [], 0 => by show [K.one] = [f K.one]; rw [h1]
  | [], _ + 1 => rfl
  | _ :: _, 0 => by show [K.one] = [f K.one]; rw [h1]
  | x :: L, k + 1 => by
    show (altk K (L.map f) k).map (K.mul (f x)) ++ altk K (L.map f) (k + 1)
      = ((altk K L k).map (K.mul x) ++ altk K L (k + 1)).map f
    rw [altk_hom f hm h1 L k, altk_hom f hm h1 L (k + 1), mm_hom K f hm x, LibEsymProdAlg.map_app']

theorem aux_congr (x : V) {g g' : Nat → List V} (h : ∀ m, g m = g' m) : ∀ k, aux K x g k = aux K x g' k
  | 0 => h 0
  | k + 1 => by
    show (aux K x g k).map (K.mul x) ++ g (k + 1) = (aux K x g' k).map (K.mul x) ++ g' (k + 1)
    rw [aux_congr x h k, h (k + 1)]

theorem aux_hom (f : V → V) (hm : ∀ x y, f (K.mul x y) = K.mul (f x) (f y)) (x : V) (g : Nat → List V) :
    ∀ k, aux K (f x) (fun m => (g m).map f) k = (aux K x g k).map f
  | 0 => rfl
  | k + 1 => by
    show (aux K (f x) (fun m => (g m).map f) k).map (K.mul (f x)) ++ (g (k + 1)).map f
      = ((aux K x g k).map (K.mul x) ++ g (k + 1)).map f
    rw [aux_hom f hm x g k, mm_hom K f hm x, LibEsymProdAlg.map_app']

theorem symk_hom (f : V → V) (hm : ∀ x y, f (K.mul x y) = K.mul (f x) (f y)) (h1 : f K.one = K.one) :
    ∀ (L : List V) (k : Nat), symk K (L.map f) k = (symk K L k).map f
  | [], 0 => by show [K.one] = [f K.one]; rw [h1]
  | [], _ + 1 => rfl
  | x :: L, k => by
    show aux K (f x) (symk K (L.map f)) k = (aux K x (symk K L) k).map f
    rw [aux_congr K (f x) (fun m => symk_hom f hm h1 L m) k, aux_hom K f hm x]

theorem pw_one (j : Nat) : LibTlatUpPow.pw K K.one j = K.one := by
  induction j with
  | zero => rfl
  | succ j ih => show K.mul (LibTlatUpPow.pw K K.one j) K.one = K.one; rw [ih]; lib_ring

theorem pw_comm (x : V) (e : Nat) : ∀ m : Nat,
    LibTlatUpPow.pw K (LibTlatUpPow.pw K x m) e = LibTlatUpPow.pw K (LibTlatUpPow.pw K x e) m
  | 0 => pw_one K e
  | m + 1 => by
    show LibTlatUpPow.pw K (K.mul (LibTlatUpPow.pw K x m) x) e
      = K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K x e) m) (LibTlatUpPow.pw K x e)
    rw [pw_mul, pw_comm x e m]

theorem rts_pow (a b : V) (j : Nat) : ∀ (N i : Nat),
    (rts K a b N i).map (fun x => LibTlatUpPow.pw K x j)
      = rts K (LibTlatUpPow.pw K a j) (LibTlatUpPow.pw K b j) N i
  | 0, i => by
    show [LibTlatUpPow.pw K (LibTlatUpPow.pw K b i) j] = [LibTlatUpPow.pw K (LibTlatUpPow.pw K b j) i]
    rw [pw_comm]
  | N + 1, i => by
    show LibTlatUpPow.pw K (K.mul (LibTlatUpPow.pw K a (N + 1)) (LibTlatUpPow.pw K b i)) j
        :: (rts K a b N (i + 1)).map (fun x => LibTlatUpPow.pw K x j)
      = K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K a j) (N + 1)) (LibTlatUpPow.pw K (LibTlatUpPow.pw K b j) i)
        :: rts K (LibTlatUpPow.pw K a j) (LibTlatUpPow.pw K b j) N (i + 1)
    rw [rts_pow a b j N (i + 1), pw_mul, pw_comm K a j, pw_comm K b j]

/-- **The q-binomial identity for every power sum.** -/
theorem pj_qbin (a b : V) (n k j : Nat) :
    tr K ((altk K (rts K a b (n + k) 0) (k + 1)).map (fun x => LibTlatUpPow.pw K x j))
      = K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K (K.mul a b) (tri k)) j)
          (tr K ((symk K (rts K a b n 0) (k + 1)).map (fun x => LibTlatUpPow.pw K x j))) := by
  have hm : ∀ x y : V, LibTlatUpPow.pw K (K.mul x y) j = K.mul (LibTlatUpPow.pw K x j) (LibTlatUpPow.pw K y j) :=
    fun x y => pw_mul K x y j
  rw [← altk_hom K _ hm (pw_one K j), ← symk_hom K _ hm (pw_one K j), rts_pow, rts_pow,
    altk_symk_tr, symk_std K, pw_comm K (K.mul a b) j (tri k), pw_mul K a b j]
end

end LibEsymAltKPow

#print axioms LibEsymAltKPow.mm_hom
#print axioms LibEsymAltKPow.altk_hom
#print axioms LibEsymAltKPow.aux_congr
#print axioms LibEsymAltKPow.aux_hom
#print axioms LibEsymAltKPow.symk_hom
#print axioms LibEsymAltKPow.pw_one
#print axioms LibEsymAltKPow.pw_comm
#print axioms LibEsymAltKPow.rts_pow
#print axioms LibEsymAltKPow.pj_qbin
