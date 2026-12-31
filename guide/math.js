/* The numerical examples are independent of the DOM so they can be checked in Node. */
(function (root) {
  'use strict';
  function peak(n, x) {
    // Normalized Fejér peak. Reduce modulo one before evaluating the sine.
    x -= Math.round(x);
    if (!x || n === 1) return 1;
    const r = n * x - Math.round(n * x);
    return (Math.sin(Math.PI * r) / (n * Math.sin(Math.PI * x))) ** 2;
  }
  function shape(ell, u, x, y) {
    return peak(2 ** (2*u), x) * peak(2 ** (ell - 2*u), y);
  }
  function surface(u, x, y, average = false) {
    if (!average) return shape(8, u, x, y);
    let sum = 0;
    for (let j = 0; j < 5; j++) sum += shape(8, j, x, y);
    return sum / 5;
  }
  function cost(x, y) {
    return Math.max(1, Math.abs(x)) * Math.max(1, Math.abs(y));
  }
  function lattice(n) {
    const points = [];
    for (let x = -n; x <= n; x++) {
      const bound = Math.floor(n / Math.max(1, Math.abs(x)));
      for (let y = -bound; y <= bound; y++) points.push([x, y]);
    }
    return points;
  }
  function layer(b1, b2) {
    const x = .75 * 2 ** -b1, y = .75 * 2 ** -b2;
    return Array.from({length:15}, (_, u) => shape(28, u, x, y));
  }
  const sum = xs => xs.reduce((a, b) => a + b, 0);
  function observations(b1, b2) {
    const p = layer(b1, b2);
    // For one observation, R_i is exactly the off-diagonal row at that point.
    const weights = p.map((v, i) => 1 / (1 + sum(p.map((w, j) => i === j ? 0 : v*w))));
    return {
      total:sum(p),
      raw:sum(p.map(v => v*v)),
      weighted:sum(p.map((v, i) => weights[i] * v*v)),
      centre:sum(weights),
      weights
    };
  }
  function loss(d, eta) {
    return (1 / eta) ** (d - 1);
  }
  function volumes(L) {
    const N = 2 ** L, J = Math.log(2 + L);
    return {N, J, small:1/N, mid:J/N, high:L/N, ratios:[1/J, 1, L/J]};
  }
  const math = {peak, shape, surface, cost, lattice, layer, sum, observations, loss, volumes};
  if (typeof module !== 'undefined' && module.exports) module.exports = math;
  else root.CrossMath = math;
})(globalThis);
