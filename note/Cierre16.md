# Alcance del certificado espacial

El objetivo en esta rama es una condición necesaria para la existencia de una cobertura finita de los enteros por congruencias de módulos impares, distintos y mayores que uno. La familia admite exponentes arbitrarios. La conjetura de Erdős 7 sobre los impares grandes pide una afirmación adicional de representación.

## Qué se comprobó

Para cada una de las seis formas hay 280 elecciones de las cuatro marcas de 7 y 140 vértices iniciales. Al cambiar de coordenadas hay que transportar simultáneamente la forma, las marcas, los cortes, la regla y el vértice. El [argumento de simetrías](Particion16.md) lleva esas 235 200 claves a 40 698 representantes. La equivalencia formal está en [Regimes16.lean](../Lean/Regimes16.lean).

[SummaryBridge16.lean](../Lean/SummaryBridge16.lean) prueba que las tres listas de registros directos son inyectivas por clave y sus imágenes coinciden exactamente con los tres conjuntos requeridos. También prueba el umbral superior para los cocientes declarados y el mínimo de reserva declarado donde se usa. Las [tres claves especiales](Hojas16.md) se cubren con 107 registros que aportan 1 502 cocientes. El kernel comprueba cada selección, su numerador y la validez de sus pesos.

El [cálculo externo](Primary16.md) reconstruye las tarifas y los máximos y produce [summary16.json](../exact/summary16.json). El verificador de Lean parte de los datos exportados. Un cociente declarado demasiado pequeño puede pasar el control del umbral. Para que ese número sirva en la prueba hace falta demostrar además que domina el coste construido en Lean.

## Cuáles son los datos fijos

[Offset16.lean](../Lean/Offset16.lean) certifica los tres valores exactos de la normalización. La prueba usa el valor de la recursión en los estados hasta 16 y la pendiente de su prolongación afín. [FirstRates16.lean](../Lean/FirstRates16.lean) certifica los seis redondeos de las dos primeras tarifas. [Book16.lean](../Lean/Book16.lean) contiene las propuestas racionales de las otras 39. El par $(n,d)$ representa $n/(d+1)$.

Para cada tarifa lineal positiva que solo consulta posiciones de 1 a 16, [Hinge16.lean](../Lean/Hinge16.lean) reduce una cota en todos los niveles a las 16 funciones indicadoras de una posición. Para el nivel $n$, el coeficiente de la posición $i$ se multiplica por $\max(n-i,0)$. [MixRates16.lean](../Lean/MixRates16.lean) y [RestRates16.lean](../Lean/RestRates16.lean) separan las dos posibilidades de la coordenada de 7. El descuento se aplica únicamente al término sin potencia positiva de 7. Se agrupan las cantidades de cada parámetro antes de redondear. Las mismas constantes acotan las pendientes que se usan en las colas.

[Fixed16.lean](../Lean/Fixed16.lean) trata las 12 tarifas residuales como funciones con una sola posición. En las 27 tarifas restantes hay $27\cdot 2\cdot 16=864$ entradas. Cuando la posición de 7 ya está ocupada se excluye directamente la rama incompatible. Son 96 entradas. El generador guarda 768 posiciones y las 12 residuales. El [contraste independiente](../logs/book16.log) compara las 49 200 evaluaciones de precios con la enumeración por productos.

## Ceros de la tabla

[Support16.lean](../Lean/Support16.lean) descarta los índices de posición que ninguna transición alcanza, incluido el estado colapsado en 16. [Nonzero16.lean](../Lean/Nonzero16.lean) cuenta los registros y [Sparse16.lean](../Lean/Sparse16.lean) demuestra que toda celda con numerador cero tiene contribución nula. Se descartan así 677 de 864 posiciones, incluidas las 96 incompatibles. La prueba que queda para los datos fijos consta de 187 entradas de perfiles y 12 residuales. El enunciado de `rank_ten_of_sparse` conserva además la hipótesis espacial `Checks16 rates16`.

## Qué exigen las comparaciones espaciales

[Checks16.lean](../Lean/Checks16.lean) formula las obligaciones con los precios determinados por la tabla fija. Cada registro impone su propio numerador $u$, incluso cuando es menor que el máximo permitido.

* Para 38 586 registros iniciales se fija el peso central y el bit de descuento del registro. Se calcula la cota gruesa en los extremos y se usa la convexidad de esa cota al interpolar. [FastBlend16.lean](../Lean/FastBlend16.lean) prueba la fórmula de ocho términos.
* Para 209 registros intermedios y 1 900 ponderados se eligen pesos enteros con suma por celda de hasta 1 000. La cota se calcula después de fijar el vértice inicial. La misma elección debe pasar en los 140 vértices residuales.
* Para los 107 registros secundarios, [Rules16.lean](../Lean/Rules16.lean) vincula los pesos de la entrada con la regla elegida. El control debe funcionar en cada caso en que se usa dicha entrada. La cota de fondos de 1 000 000 se deduce del control previo de reservas.

Si $A$ es la cota entera y $B$ los fondos enteros, se pide $120000 A\le uB$. [Gate16.lean](../Lean/Gate16.lean) prueba el cambio de escala. [FiniteRows16.lean](../Lean/FiniteRows16.lean) da una vía equivalente para el criterio espacial con tablas de niveles menores de 200 y una cota de pendiente. Las consultas relevantes llegan como máximo al índice 140.

## Reproducción

Tras instalar las dependencias indicadas en el README, desde la raíz se usa

```sh
bash checks/quick.sh
JOBS=4 bash checks/reproduce16.sh
python3 exact/book16.py --check
```

El control rápido compara los generadores con los datos guardados. La segunda orden vuelve a compilar las bibliotecas y calcula de nuevo todos los representantes. Exige igualdad byte por byte con el resumen guardado y comprueba las exportaciones de Lean. La tercera compara las fracciones de los perfiles con la construcción independiente de tarifas. Se requieren las aserciones activas de Python. El README detalla la repetición en el kernel.
