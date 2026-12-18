/-
  lang/LevelFac — the level factors of the Hensel lifting, read through a ring map (LGL P2d-0, T4, K7c, MG9d-3c-3h,
  toward the roots of the layer polynomial in Tower.galois). For a state St of the degree-preserving lifting at
  level k (lang/HenselDegSeq.DSt, g = G1 G2 + m^(k+1) e + H f) and a ring map φ : S → T with φ(H) = 0, at every s,
      g(s) = G1(s) G2(s) + φ(m^(k+1)) e(s)                                                         (fac_ev)
  the hypothesis hfac of lang/RootDichV.dich_idxV. Two lists of the same length whose coefficients agree modulo M
  have values that agree modulo M (CongL, congL_of_coef, congL_map, congL_app, ev_congL); with
  lang/HenselCompat.compat_levels this gives, for k ≤ n,
      G1_n(s) = G1_k(s) + φ(m^(k+1)) E                                                            (compat_ev)
  the hypothesis hGc of lang/RootIdxV.pick_idx_intV.
    alg_fac, fac_ev, CongL (congL_cons/head/tail/nc/cn), congL_of_coef, congL_map, congL_app, ev_congL, compat_ev
  Lean 4 core plus lang/FactorRoot, lang/HenselCompat, lang/LayerRootSeq; proofs by hand (lib_ring), no axioms.
-/
import lang.FactorRoot
import lang.HenselCompat
import lang.LayerRootSeq
import lib.RingTac

namespace LevelFac

open DetChain LibRing
open LibPoly (ev)
open Found.Mot55 (RHom)
open Found.Mot57 (coef)
open Found.Mot60 (ZTest PolT mk polRing)
open HenselDegSeq (DSt dSeq)
open FactorRoot (EV EV_mk EV_add EV_mul EV_C coef_mapH)

theorem alg_fac {T : Type} (L : CRing T) (X1 X2 P H E F : T) (hH : H = L.zero) :
    L.add (L.mul X1 X2) (L.add (L.mul P E) (L.mul H F)) = L.add (L.mul X1 X2) (L.mul P E) := by
  subst hH
  lib_ring

section
variable {S T : Type} (K : CRing S) (L : CRing T) (φ : RHom K L)

/-- **the level factorization evaluated through φ, with φ(H) = 0.** -/
theorem fac_ev (Z : ZTest K) (s : T) {g a b : List S} {m H : S} {r k : Nat} (St : DSt K Z g a b m H r k)
    (hH : φ.f H = L.zero) :
    ev L (g.map φ.f) s = L.add
      (L.mul (ev L ((St.g1 ++ [K.one]).map φ.f) s) (ev L (St.G2.map φ.f) s))
      (L.mul (φ.f (pw K m (k + 1))) (ev L (St.e.map φ.f) s)) := by
  have h := congrArg (EV K L φ Z s) St.hg
  rw [EV_mk, EV_add, EV_mul, EV_add, EV_mul, EV_mul, EV_C, EV_C, EV_mk K L φ Z s (St.g1 ++ [K.one]),
    EV_mk K L φ Z s St.G2, EV_mk K L φ Z s St.e] at h
  rw [h]
  exact alg_fac L _ _ _ _ _ _ hH

end

section
variable {T : Type} (L : CRing T)

/-- two lists of the same length, coefficientwise congruent modulo M. -/
def CongL (M : T) : List T → List T → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | a :: p, b :: q => And (Exists fun c : T => b = L.add a (L.mul M c)) (CongL M p q)

theorem congL_cons (M a b : T) (p q : List T) (hab : Exists fun c : T => b = L.add a (L.mul M c))
    (hpq : CongL L M p q) : CongL L M (a :: p) (b :: q) := And.intro hab hpq

theorem congL_head (M a b : T) (p q : List T) (h : CongL L M (a :: p) (b :: q)) :
    Exists fun c : T => b = L.add a (L.mul M c) := And.left (show And _ (CongL L M p q) from h)

theorem congL_tail (M a b : T) (p q : List T) (h : CongL L M (a :: p) (b :: q)) : CongL L M p q :=
  And.right (show And (Exists fun c : T => b = L.add a (L.mul M c)) _ from h)

theorem congL_nc (M b : T) (q : List T) (h : CongL L M [] (b :: q)) : False := h

theorem congL_cn (M a : T) (p : List T) (h : CongL L M (a :: p) []) : False := h

theorem congL_of_coef (M : T) : ∀ p q : List T, p.length = q.length →
    (∀ i, Exists fun c : T => coef L q i = L.add (coef L p i) (L.mul M c)) → CongL L M p q
  | [], [], _, _ => True.intro
  | [], _ :: _, h, _ => Nat.noConfusion h
  | _ :: _, [], h, _ => Nat.noConfusion h
  | a :: p, b :: q, h, hc => congL_cons L M a b p q (hc 0) (congL_of_coef M p q (Nat.succ.inj h) (fun i => hc (i + 1)))

theorem congL_app (M c : T) : ∀ p q : List T, CongL L M p q → CongL L M (p ++ [c]) (q ++ [c])
  | [], [], _ => congL_cons L M c c [] [] ⟨L.zero, by lib_ring⟩ True.intro
  | [], b :: q, h => False.elim (congL_nc L M b q h)
  | a :: p, [], h => False.elim (congL_cn L M a p h)
  | a :: p, b :: q, h => congL_cons L M a b (p ++ [c]) (q ++ [c]) (congL_head L M a b p q h)
      (congL_app M c p q (congL_tail L M a b p q h))

/-- **congruent coefficients give congruent values.** -/
theorem ev_congL (M x : T) : ∀ p q : List T, CongL L M p q →
    Exists fun E : T => ev L q x = L.add (ev L p x) (L.mul M E)
  | [], [], _ => ⟨L.zero, by
      show L.zero = L.add L.zero (L.mul M L.zero)
      lib_ring⟩
  | [], b :: q, h => False.elim (congL_nc L M b q h)
  | a :: p, [], h => False.elim (congL_cn L M a p h)
  | a :: p, b :: q, h =>
    match congL_head L M a b p q h, ev_congL M x p q (congL_tail L M a b p q h) with
    | ⟨c, hc⟩, ⟨E, hE⟩ => ⟨L.add c (L.mul x E), by
        show L.add b (L.mul x (ev L q x)) = L.add (L.add a (L.mul x (ev L p x))) (L.mul M (L.add c (L.mul x E)))
        rw [hc, hE]
        lib_ring⟩

end

section
variable {S T : Type} (K : CRing S) (L : CRing T) (φ : RHom K L)

theorem congL_map (M : S) : ∀ p q : List S, CongL K M p q → CongL L (φ.f M) (p.map φ.f) (q.map φ.f)
  | [], [], _ => True.intro
  | [], b :: q, h => False.elim (congL_nc K M b q h)
  | a :: p, [], h => False.elim (congL_cn K M a p h)
  | a :: p, b :: q, h =>
    match congL_head K M a b p q h with
    | ⟨c, hc⟩ => congL_cons L (φ.f M) (φ.f a) (φ.f b) (p.map φ.f) (q.map φ.f) ⟨φ.f c, by
        rw [hc, φ.add, φ.mul]⟩ (congL_map M p q (congL_tail K M a b p q h))

/-- **compatible levels evaluate to congruent values**: for k ≤ n, G1_n(s) ≡ G1_k(s) modulo φ(m^(k+1)). -/
theorem compat_ev (Z : ZTest K) (s : T) {g a b : List S} {m H : S} {r : Nat} (S0 : DSt K Z g a b m H r 0)
    (k n : Nat) (hkn : k ≤ n) :
    Exists fun E : T => ev L (((dSeq S0 n).g1 ++ [K.one]).map φ.f) s
      = L.add (ev L (((dSeq S0 k).g1 ++ [K.one]).map φ.f) s) (L.mul (φ.f (pw K m (k + 1))) E) := by
  have hlen : (dSeq S0 k).g1.length = (dSeq S0 n).g1.length :=
    (dSeq S0 k).len.trans (dSeq S0 n).len.symm
  have hc : CongL K (pw K m (k + 1)) (dSeq S0 k).g1 (dSeq S0 n).g1 :=
    congL_of_coef K (pw K m (k + 1)) _ _ hlen
      (fun i => HenselCompat.compat_levels K Z g a b m H r S0 k n hkn i)
  have hm := congL_map K L φ (pw K m (k + 1)) _ _ (congL_app K (pw K m (k + 1)) K.one _ _ hc)
  rw [LayerRootSeq.map_app1 φ.f K.one (dSeq S0 k).g1,
    LayerRootSeq.map_app1 φ.f K.one (dSeq S0 n).g1] at hm
  rw [LayerRootSeq.map_app1 φ.f K.one (dSeq S0 k).g1,
    LayerRootSeq.map_app1 φ.f K.one (dSeq S0 n).g1]
  exact ev_congL L (φ.f (pw K m (k + 1))) s _ _ hm

end

end LevelFac

#print axioms LevelFac.alg_fac
#print axioms LevelFac.fac_ev
#print axioms LevelFac.CongL
#print axioms LevelFac.congL_cons
#print axioms LevelFac.congL_head
#print axioms LevelFac.congL_tail
#print axioms LevelFac.congL_nc
#print axioms LevelFac.congL_cn
#print axioms LevelFac.congL_of_coef
#print axioms LevelFac.congL_app
#print axioms LevelFac.ev_congL
#print axioms LevelFac.congL_map
#print axioms LevelFac.compat_ev
