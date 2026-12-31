#!/usr/bin/env python3
"""Regenerate the two vector copies of the appendix illustration."""
from math import pi, sin
from pathlib import Path
from html import escape
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor

ROOT = Path(__file__).resolve().parents[1]
L, n, s = 28, 36, 4.5
stride = 2
terms = L // stride + 1
width, height = 236, 193
ink, rust = "#153f4d", "#bc4625"
x0, y0 = 27.0, 7.0


def value(i, j):
    def peak(a, b):
        x = .75 * 2.0**(-b)
        return (sin(pi * 2**a * x) / (2**a * sin(pi * x)))**2
    return sum(peak(a, i)*peak(L-a, j) for a in range(0, L+1, stride))


def color(x):
    light, dark = (240, 246, 244), (0, 86, 87)
    return "#%02x%02x%02x" % tuple(round(a + (b-a)*x/terms) for a,b in zip(light, dark))


def render():
    pdf = canvas.Canvas(str(ROOT / "paper/peaks-levels.pdf"),
                        pagesize=(width, height), invariant=True, pageCompression=1)
    pdf.setTitle("Fifteen Fejer peaks at equal total resolution")
    pdf.setAuthor("Jan Vorel")
    svg = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
           f'viewBox="0 0 {width} {height}" role="img">',
           '<title>Fifteen peaks in dimension two. The highest values occur when '
           'both coordinates approach zero.</title>']

    def label(x, y, string, anchor="middle", size=8):
        pdf.setFont("Helvetica", size)
        pdf.setFillColor(HexColor(ink))
        {"middle":pdf.drawCentredString, "start":pdf.drawString, "end":pdf.drawRightString}[anchor](
            x, height-y, str(string))
        svg.append(f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-family="Helvetica,Arial,sans-serif" '
                   f'font-size="{size}" fill="{ink}">{escape(str(string))}</text>')

    def tile(x, y, w, h, v):
        col = color(v)
        pdf.setFillColor(HexColor(col))
        pdf.rect(x, height-y-h, w, h, stroke=0, fill=1)
        svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{col}"/>')

    for i in range(1,n+1):
        for j in range(1,n+1):
            tile(x0+s*(i-1), y0+s*(n-j), s+.08, s+.08, value(i,j))
    for k in (1, 6, 12, 18, 24, 30, 36):
        label(x0+s*(k-.5), y0+s*n+11, k)
        label(x0-4, y0+s*(n-k+.5)+2.5, k, "end")
    label(x0+s*n/2, height-2, "Level in the first coordinate")
    label(5, 90, "b")
    label(9.4, 92, "2", size=6)
    label(178, height-3, "b")
    label(182.4, height-1, "1", size=6)
    x1, y1 = x0, y0+s*(n-L+1)
    x2, y2 = x0+s*(L-1), y0+s*n
    pdf.setDash(3, 2)
    pdf.setStrokeColor(HexColor(rust))
    pdf.setLineWidth(1)
    pdf.line(x1, height-y1, x2, height-y2)
    svg.append(f'<path d="M{x1} {y1} L{x2} {y2}" stroke="{rust}" stroke-dasharray="3,2"/>')
    for i in range(120):
        tile(201, 26+i, 8, 1.06, 15-i/8)
    for k in (0, 5, 10, 15):
        label(213, 149-8*k, k, "start")
    label(205, 18, "F")
    svg.append('</svg>')
    pdf.showPage()
    pdf.save()
    (ROOT / "guide/peaks-levels.svg").write_text("\n".join(svg)+"\n")


if __name__ == "__main__":
    render()
