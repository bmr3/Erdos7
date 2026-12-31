# Comprobación aritmética en Lean de los tres cofactores

Se comprueba la parte finita de [Triple23](Triple23.md) con Lean 4.28.0, sin importar Mathlib. Las 244 comprobaciones se reúnen en [OddCoverTriple23.arithmetic](../Lean/TripleAudit23.lean). El teorema tiene por tipo una conjunción de identidades de verificadores cerrados. La interpretación de las cantidades en el plano, la distorsión condicional, la demostración de la suficiencia del recorrido y las colas infinitas pertenecen a la demostración escrita.

## Precios y momentos

[TriplePrice23](../Lean/TriplePrice23.lean) numera los cofactores especiales de 0 a 26 siguiendo el orden del diccionario del verificador. El índice 27 representa el tipo exterior. Cada par $(a,b)$ de **terms** da el término $b(u-a)_+/22680$.

La entrada del momento $h$ contiene $\lceil10^{12}J_h(1/2,3/4)\rceil$. Las comprobaciones recorren $2\le h\le63$ con la identidad

$$
16\sum_{b=1}^q (h-ab)5^{-b}=4h-5a+[a(4q+5)-4h]5^{-q},
\qquad q=\lfloor h/a\rfloor.
$$

En **correctMoment** se multiplican los sumandos por $15^h/3^a$, para lo cual todas las divisiones son exactas. Después, los precios explícitos y ocho bloques de subconjuntos no vacíos de las siete coordenadas se computan por separado y se contrastan con sus valores propuestos. Se redondean hacia arriba en unidades de $10^{-12}$ tanto los términos constantes como los dos coeficientes. El verificador compara su suma con $234938/10^6$, $3/4$ y $1/2$, respectivamente.

## Perfiles

[TripleProfiles23](../Lean/TripleProfiles23.lean) contiene 349 propuestas de coste de referencia y comprueba la fórmula (3) de la nota. La clave de cada propuesta guarda el índice $i$ del siete y hasta dos excesos de potencia pura. La columna de cada perfil tiene también el índice de la fila $k$ de los ocho parámetros admisibles y el coste redondeado hacia arriba en unidades de $10^{-9}$.

En la coordenada $p$ escribimos $N=5(p-1)p^2$, $Y=N(1-x_p)$, $D=\max(N/5,Y-15k_pp^2)$, de modo que $c_p=N/D$. La estructura **Law** almacena un denominador común $w$ y los numeradores del coste acumulado, la media y las cinco probabilidades de los estados 1 a 5. La corrección del estado 6 se anula siempre porque $k_p\le6$. Cada paso multiplica $w$ por $D(p-1)p^5$. El cálculo de la media usa la serie completa, y las probabilidades usan la convolución multiplicativa indicada en la nota.

## Extremos

[TripleLocal23](../Lean/TripleLocal23.lean) utiliza el índice 28 para indicar la ausencia del segundo elemento. La tabla comprimida de precios se compara con las definiciones originales y los pares especiales de primos se contrastan con el producto correspondiente. Para cada $i\in\{2,3,4\}$ y cada primer tipo se recorren todos los segundos tipos admisibles, incluida la pareja de dos exteriores cuando $i\le3$.

Cada línea se codifica en base $10^7$. El dígito $10^4j+100e+t$ indica la propuesta $j$ y las intensidades $e,t$ de la esquina. La prueba comprueba la clave de cada perfil, añade los términos mixtos por (4) con redondeo individual hacia arriba y verifica el coste estrictamente inferior a $1249/1250$. A partir de la última primera intensidad cubierta $l$, exige $e>l$ y que el punto $(l+1,t+1)$ ya tenga precio prohibitivo en el caso de dos elementos. Así, por monotonía de los precios, los puntos permitidos con primera intensidad entre $l+1$ y $e$ no exceden la esquina en ninguna coordenada. Para un solo elemento se exige $t=0$. Al finalizar, el primer valor siguiente con la intensidad mínima del segundo tipo tiene precio prohibitivo. El recorrido incluye las 5 190 esquinas.

## Alturas

[TripleHeight23](../Lean/TripleHeight23.lean) añade dos teoremas a las 244 comprobaciones. **tail_constants** verifica las identidades aritméticas de $D$ y $H(3)$. **bounded_costs** comprueba los tres presupuestos de la sección 5 con los mismos bloques de precios de la comprobación general. La deducción de la pérdida al descartar clases y su interpretación como cota de medida siguen siendo escritas.

## Reproducción

Desde la raíz del repositorio, con Lean 4.28.0 disponible en el entorno, ejecutar

~~~sh
cd Lean
export LEAN_PATH=.
ulimit -s 262144
for mod in TriplePrice23 TripleProfiles23 TripleLocal23 TripleAudit23 TripleHeight23
do
  lean -j1 -s 131072 -o "$mod.olean" "$mod.lean" || exit 1
  leanchecker --verbose "$mod" || exit 1
done
~~~

La [auditoría](../logs/triple_kernel23.log) registra los resultados y los axiomas del teorema conjunto.
