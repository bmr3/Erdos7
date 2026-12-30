# Invariancia del precio al retirar filas inactivas

Sea $f:\mathrm{Fin}(m)\to\mathrm{Fin}(n)$ inyectiva. Si el peso $w$ se anula fuera de la imagen de $f$, el lema `OddCoverMixed.explicit7_restrict_real` demuestra que el precio con las $n$ filas coincide con el de las $m$ filas retenidas:

$$P(d,w,k,x,y)=P(d\circ f,w\circ f,k,x,y).$$

El resultado es exacto para todo $1\le k\le 3$, todos los valores reales de las marcas $x,y$ y también cuando $m=0$. El corolario `OddCoverMixed.explicit7_restrict` lo especializa a los tres topes de la mezcla.

El punto delicado es que al retirar filas puede disminuir la altura máxima de cada eje. Sean $H$ y $h$ las alturas antes y después, con $h\le H$. Las leyes de niveles coinciden en $j<h$. La función restante $G(j)$ toma el valor constante $G(h)$ cuando $j\ge h$, porque entonces ya se han admitido todas las profundidades conservadas. En el primer eje el factor de descuento sólo actúa en el nivel cero, y $h\ge 1$. Se centra la función restándole $G(h)$. Las dos leyes tienen masa uno, así que restar esa constante no modifica la diferencia de las esperanzas. Todos los términos desde $h$ desaparecen y las sumas restantes coinciden. El argumento se itera sobre la lista de ejes.

En el coste directo de 7, la altura del sumatorio es el máximo exponente más dos. Incluso si se retiran todas las filas, las dos posiciones de las marcas se conservan. En cada término adicional la cuenta de incidencias es nula, ambas marcas son nulas y la bisagra se evalúa en $\max(1-k,0)=0$.

La hipótesis de peso cero es esencial en esta demostración. Para descartar filas de peso positivo hace falta otro mayorante.
