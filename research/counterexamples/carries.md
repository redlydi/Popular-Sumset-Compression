# REFUTED • One popular lift suffices without a multiplicity bound

Take 2k binary digits of weights 4^i,2·4^i for 0≤i<k. Their box
maps bijectively to [0,n−1], n=4^k. Let D=(n−1)/3 and s=n−1+D.
Then r(s)=n−D>2n/3. Any lift gives a signed binary expansion of D
by subtracting 1 in every sum digit. Group the signed digits in pairs
to give coefficients c_i in [−3,3] at powers of four. Comparing with
the all-ones base-four expansion gives an incoming carry h_0=0 and
h_{i+1}=(c_i+h_i−1)/4, integral by equality of the expansions.
Inductively h_i is 0 or −1, so c_i≡1 or 2 mod 4, never zero.
Thus at least k binary digits are noncentral and the largest lift has
at most n/2^k=√n representations. Equality holds by taking c_i=1
with one nonzero digit per pair. This refutes the lifting shortcut.
The image interval satisfies PSCC by the rank-one construction.
