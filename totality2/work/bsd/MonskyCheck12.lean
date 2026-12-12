/-
  bsd/MonskyCheck12.lean — T39 cycle 330 (goal G65): Monsky's 2-Selmer matrix for squarefree 2201 ≤ n ≤ 2400, by rfl.
  s₂(n) = 0 for 36 of them (rank 0, Ш[2] = 0 with Monsky's theorem, cited); the other 87 values as listed
  (monsky.py). 
-/
import bsd.MonskyCheck

namespace MonskyCheck12
open MonskyCheck

def zeroList : List Nat := [2202, 2203, 2210, 2211, 2217, 2218, 2226, 2227, 2234, 2235, 2242, 2243, 2251, 2266, 2267, 2274, 2283, 2290, 2291, 2314, 2315, 2321, 2330, 2339, 2345, 2346, 2347, 2354, 2355, 2361, 2362, 2363, 2370, 2371, 2378, 2387]
def posList : List (Nat × Nat) := [(2201, 2), (2206, 1), (2207, 1), (2213, 1), (2215, 1), (2219, 2), (2221, 1), (2222, 1), (2229, 1), (2230, 1), (2231, 1), (2233, 2), (2237, 1), (2238, 1), (2239, 1), (2245, 3), (2246, 1), (2247, 1), (2249, 2), (2253, 1), (2255, 1), (2257, 2), (2258, 2), (2261, 1), (2262, 1), (2263, 1), (2265, 2), (2269, 1), (2270, 1), (2271, 1), (2273, 2), (2278, 3), (2279, 1), (2281, 2), (2282, 2), (2285, 1), (2287, 1), (2289, 2), (2293, 1), (2294, 1), (2297, 2), (2298, 2), (2301, 1), (2302, 1), (2305, 2), (2306, 2), (2307, 2), (2309, 1), (2310, 1), (2311, 1), (2317, 1), (2318, 1), (2319, 1), (2323, 2), (2326, 1), (2327, 1), (2329, 4), (2333, 1), (2334, 1), (2335, 1), (2337, 2), (2338, 2), (2341, 1), (2342, 1), (2343, 1), (2351, 1), (2353, 2), (2357, 1), (2359, 3), (2365, 1), (2369, 2), (2373, 1), (2374, 1), (2377, 2), (2379, 2), (2381, 1), (2382, 1), (2383, 1), (2386, 2), (2389, 1), (2390, 1), (2391, 1), (2393, 2), (2395, 2), (2397, 1), (2398, 1), (2399, 1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_zero12 : zeroList.all (fun n => Nat.beq (s2 n) 0) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_pos12 : posList.all (fun (n, s) => Nat.beq (s2 n) s) = true := rfl

end MonskyCheck12

#print axioms MonskyCheck12.sel_zero12
#print axioms MonskyCheck12.sel_pos12
