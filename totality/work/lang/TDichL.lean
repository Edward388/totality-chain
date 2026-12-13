/-
  lang/TDichL — the ℓ-adic dichotomy of lang/TDich in the layer ℤ[y]/(G) (LGL P2d-0, T4, K7c, MG9d-3c-1, toward
  the roots of the layer polynomial in Tower.galois). Let G = φ^(e′+1) + ℓ F in the layer, with φ = p ++ [1] monic
  of degree f′ + 1, (e′+1)(f′+1) ≤ deg G, p irreducible modulo ℓ = j + 2 and Dedekind's condition
  F U + t V = 1 + ℓ W (t = φ(θ)). The two hypotheses of TDich.dich_or are filled in:
      (units)      inM u = false ⇒ u u′ = 1 + ℓ^(N+1) y                     (hout_layer: LayerU.out_unit, ru_lift)
      (valuation)  t^c = ℓ^M a with c < (e′+1) M is impossible             (hval_layer: div_split, TVal.val_bound)
  so for x β = ℓ^M z, K + L = M, M + s = N + 1
      x = t^((e′+1) K) w + ℓ^(N+1) y    or    β = t^((e′+1) L) w + ℓ^(N+1) y                      (dich_layer)
    le_split, div_split, deg_bound, ru_lift, hout_layer, hval_layer, dich_layer
  Lean 4 core plus lang/TDich, lang/LayerU, lang/Order; proofs by hand (lib_ring), no axioms.
-/
import lang.TDich
import lang.LayerU
import lang.Order
import lib.RingTac

namespace TDichL

open DetChain LibRing
open LibInt (intR)
open Found.Mot60 (mk)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)
open MonicD (MonicD)

theorem le_split : ∀ m n : Nat, m ≤ n → Exists fun k : Nat => n = m + k
  | 0, n, _ => ⟨n, (Nat.zero_add n).symm⟩
  | _ + 1, 0, h => nomatch h
  | m + 1, n + 1, h => by
    obtain ⟨k, hk⟩ := le_split m n (Nat.le_of_succ_le_succ h)
    exact ⟨k, by rw [hk, Nat.succ_add]⟩

/-- c < e M ⇒ c = e q + r with r < e and M = q + 1 + s. -/
theorem div_split (e' c M : Nat) (h : c < (e' + 1) * M) :
    Exists fun q : Nat => Exists fun r : Nat => Exists fun s : Nat =>
      c = (e' + 1) * q + r ∧ r < e' + 1 ∧ M = q + 1 + s := by
  obtain ⟨q, r, hc, hr⟩ := Order.divmod e' c
  rw [Nat.mul_comm q (e' + 1)] at hc
  cases Nat.lt_or_ge q M with
  | inl hq =>
    obtain ⟨s, hs⟩ := le_split (q + 1) M hq
    exact ⟨q, r, s, hc, hr, hs⟩
  | inr hq =>
    exfalso
    have h1 : (e' + 1) * M ≤ c := by
      rw [hc]
      exact Nat.le_trans (Nat.mul_le_mul_left (e' + 1) hq) (Nat.le_add_right _ r)
    exact Nat.lt_irrefl c (Nat.lt_of_lt_of_le h (h1))

/-- r < e and e (f′+1) ≤ deg G ⇒ r (f′+1) + 1 ≤ deg G. -/
theorem deg_bound (e' f' r n : Nat) (hr : r < e' + 1) (hdeg : (e' + 1) * (f' + 1) ≤ n) : r * (f' + 1) + 1 ≤ n := by
  have h1 : r * (f' + 1) + 1 ≤ (r + 1) * (f' + 1) := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le f')) _
  exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_right (f' + 1) hr) hdeg)

section
variable {R : Type} (K : CRing R)

/-- **a unit modulo (ℓ, t) is a unit modulo every ℓ^N** when t^e ∈ ℓ R. -/
theorem ru_lift (t F a U V W l : R) (e : Nat) (hG : K.add (pw K t e) (K.mul l F) = K.zero)
    (hB : K.add (K.mul a U) (K.mul t V) = K.add K.one (K.mul l W)) (N : Nat) :
    Exists fun X : R => Exists fun Y : R => K.mul a X = K.add K.one (K.mul (pw K l N) Y) := by
  obtain ⟨Z, hZ⟩ := UnitNil.bin_l K (K.mul t V) (K.neg W) l e
  have hab : K.mul a U = sub K K.one (K.add (K.mul t V) (K.mul l (K.neg W))) := by
    calc K.mul a U = K.add (K.add (K.mul a U) (K.mul t V)) (K.neg (K.mul t V)) := by lib_ring
      _ = K.add (K.add K.one (K.mul l W)) (K.neg (K.mul t V)) := by rw [hB]
      _ = _ := by lib_ring
  have ht : pw K t e = K.neg (K.mul l F) := by
    calc pw K t e = K.add (K.add (pw K t e) (K.mul l F)) (K.neg (K.mul l F)) := by lib_ring
      _ = K.add K.zero (K.neg (K.mul l F)) := by rw [hG]
      _ = K.neg (K.mul l F) := by lib_ring
  have hm : pw K (K.add (K.mul t V) (K.mul l (K.neg W))) e
      = K.mul l (K.add Z (K.neg (K.mul F (pw K V e)))) := by
    rw [hZ, UnitNil.pw_mul', ht]
    lib_ring
  obtain ⟨X, hX⟩ := UnitNil.unit_lift K a U _ l _ e hab hm N
  refine ⟨X, K.neg (pw K (K.add Z (K.neg (K.mul F (pw K V e)))) N), ?_⟩
  rw [hX]
  show K.add K.one (K.neg (K.mul (pw K l N) (pw K (K.add Z (K.neg (K.mul F (pw K V e)))) N))) = _
  lib_ring

end

/-- **(units) in the layer**: failing the test (ℓ, φ(θ)) ⇒ invertible modulo ℓ^(N+1). -/
theorem hout_layer (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (g p : List Int)
    (hI : ResField.Irr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (p.map (IntRed.rho (j + 1)).f))
    (F : QT intR intZT g) (e : Nat)
    (hG : (qRing intR intZT g).add (pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT (p ++ [intR.one]))) e)
      ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) F) = (qRing intR intZT g).zero)
    (N : Nat) (u : QT intR intZT g) (hu : LayerM.inM j g p u = false) :
    Exists fun u' : QT intR intZT g => Exists fun y : QT intR intZT g =>
      (qRing intR intZT g).mul u u' = (qRing intR intZT g).add (qRing intR intZT g).one
        ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) (N + 1)) y) := by
  obtain ⟨U, V, W, hB⟩ := LayerU.out_unit j hpr g p hI u hu
  exact ru_lift (qRing intR intZT g) _ F u U V W _ e hG hB (N + 1)

/-- **(valuation) in the layer**: t^c = ℓ^M a with c < e M is impossible. -/
theorem hval_layer (g : List Int) (l' : Nat) (φ : List Int) (f' : Nat) (hφ : MonicD intR φ (f' + 1)) (e' : Nat)
    (hdeg : (e' + 1) * (f' + 1) ≤ g.length) (F' : QT intR intZT g)
    (hte : pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT φ)) (e' + 1)
      = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (l' + 2))) F')
    (hU : ∀ N : Nat, Exists fun X : QT intR intZT g => Exists fun Y : QT intR intZT g =>
      (qRing intR intZT g).mul F' X = (qRing intR intZT g).add (qRing intR intZT g).one
        ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) N) Y))
    (M : Nat) (c : Nat) (a : QT intR intZT g) (hc : c < (e' + 1) * M)
    (h : pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT φ)) c
      = (qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) M) a) : False := by
  obtain ⟨q, r, s, hcq, hr, hM⟩ := div_split e' c M hc
  rw [hcq, hM] at h
  exact TVal.val_bound g l' φ (f' + 1) hφ (e' + 1) r (deg_bound e' f' r g.length hr hdeg) F' hte hU q s a h

/-- **the dichotomy in the layer.** -/
theorem dich_layer (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (g p : List Int)
    (hI : ResField.Irr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (p.map (IntRed.rho (j + 1)).f))
    (f' : Nat) (hφ : MonicD intR (p ++ [intR.one]) (f' + 1)) (e' : Nat) (hdeg : (e' + 1) * (f' + 1) ≤ g.length)
    (F U V W : QT intR intZT g)
    (hG : (qRing intR intZT g).add
      (pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT (p ++ [intR.one]))) (e' + 1))
      ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) F) = (qRing intR intZT g).zero)
    (hB : (qRing intR intZT g).add ((qRing intR intZT g).mul F U)
      ((qRing intR intZT g).mul (qred intR intZT g (mk intR intZT (p ++ [intR.one]))) V)
      = (qRing intR intZT g).add (qRing intR intZT g).one
        ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) W))
    (N M s : Nat) (hs : M + s = N + 1) (K1 L1 : Nat) (hKL : K1 + L1 = M) (x β z : QT intR intZT g)
    (hxb : (qRing intR intZT g).mul x β
      = (qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) M) z) :
    Or (Exists fun w : QT intR intZT g => Exists fun y : QT intR intZT g =>
        x = (qRing intR intZT g).add
          ((qRing intR intZT g).mul
            (pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT (p ++ [intR.one]))) ((e' + 1) * K1)) w)
          ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) (N + 1)) y))
      (Exists fun w : QT intR intZT g => Exists fun y : QT intR intZT g =>
        β = (qRing intR intZT g).add
          ((qRing intR intZT g).mul
            (pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT (p ++ [intR.one]))) ((e' + 1) * L1)) w)
          ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) (N + 1)) y)) := by
  obtain ⟨X, Y, hX⟩ := UnitNil.unit_ded (qRing intR intZT g) _ F U V W _ (e' + 1) hG hB N
  have hte : pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT (p ++ [intR.one]))) (e' + 1)
      = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) ((qRing intR intZT g).neg F) := by
    calc pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT (p ++ [intR.one]))) (e' + 1)
        = (qRing intR intZT g).add ((qRing intR intZT g).add
            (pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT (p ++ [intR.one]))) (e' + 1))
            ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) F))
          ((qRing intR intZT g).neg ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) F)) := by
          lib_ring
      _ = (qRing intR intZT g).add (qRing intR intZT g).zero
          ((qRing intR intZT g).neg ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) F)) := by
          rw [hG]
      _ = _ := by lib_ring
  have hU : ∀ n : Nat, Exists fun X : QT intR intZT g => Exists fun Y : QT intR intZT g =>
      (qRing intR intZT g).mul ((qRing intR intZT g).neg F) X = (qRing intR intZT g).add (qRing intR intZT g).one
        ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (j + 2))) n) Y) := by
    intro n
    obtain ⟨X1, Y1, h1⟩ := UnitNil.unit_ded (qRing intR intZT g) _ F U V W _ (e' + 1) hG hB n
    refine ⟨(qRing intR intZT g).neg X1, Y1, ?_⟩
    rw [← h1]
    lib_ring
  exact TDich.dich_or (qRing intR intZT g) _ F _ X Y e' N hG hX (LayerM.inM j g p)
    (fun z hz => LayerM.in_ideal j g p z hz)
    (fun u hu => hout_layer j hpr g p hI F (e' + 1) hG N u hu) M s hs
    (fun c a hc h => hval_layer g j (p ++ [intR.one]) f' hφ e' hdeg _ hte hU M c a hc h) K1 L1 hKL x β z hxb

end TDichL

#print axioms TDichL.le_split
#print axioms TDichL.div_split
#print axioms TDichL.deg_bound
#print axioms TDichL.ru_lift
#print axioms TDichL.hout_layer
#print axioms TDichL.hval_layer
#print axioms TDichL.dich_layer
